import Crypto.Compat.MemoryAgreement
import Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Pad
import Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Execution
import Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Words
import Hkdf.Proofs.Standard.Finalize.Suffix.Rekey.Preservation

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Finalize.Suffix.Rekey

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.SHA256
open Hkdf.Proofs.Common.StreamPadding (base)
open Hkdf.Proofs.Common.StreamPadding.Execution

private theorem preserved_bytes {s t : RamState} {p : BitVec 64} {n : Nat} {bytes : ByteArray}
    (same : (Component.mem p n).Agrees s t)
    (old : (MemoryRegion.mk p.toNat n).HasBytes s.external bytes) :
    (MemoryRegion.mk p.toNat n).HasBytes t.external bytes := by
  refine ⟨old.1, fun i => ?_⟩
  have size : bytes.size = n := old.1
  have hi : i.val < n := size ▸ i.isLt
  simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    (Crypto.Compat.ram_agrees_byte same i.val hi).trans (by
      simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using old.2 i)

private theorem outer_pad (block : ByteArray) :
    HMAC.xorPad (HMAC.xorPad block 0x36) 0x6a = HMAC.xorPad block 0x5c := by
  apply ByteArray.ext
  simp only [HMAC.xorPad, Array.map_map, Function.comp_def, UInt8.xor_assoc]
  rfl

private theorem pad_saved {s t : RamState} {p : BitVec 64}
    (effect : AgreesExcept (Common.Pad.components p) s t) : CalleeSavedRegistersUnchanged s t := by
  intro r member
  apply Common.StreamPadding.reg_agrees effect
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Common.Pad.components, Common.StreamPadding.regIndex, X86.Syntax.Reg.fin] <;> decide

/-- Observers of the exact rekey instruction blocks, padding loops and SHA calls. -/
structure Runner [Bindings] (initial : RamState) (boundary : ReturnBoundary) (picked : RamState → Prop)
    (setupDecode : Bool → RamState → Option (List Write)) (copyDecode : RamState → Option (List Write)) : Prop where
  setupRows : ∀ outer, _root_.Crypto.BlockRow.Checked (setupDecode outer) (Stages.setupRows outer)
  copyRows : _root_.Crypto.BlockRow.Checked copyDecode Stages.copy_runRows
  pad : ∀ (outer : Bool) {s u t bytes}, picked s → s.RIP = (if outer then 0x2000e159 else 0x2000e0c0) →
    Advances boundary 2 s u →
    Common.Pad.Pre (padVariant outer) boundary u (base .hmac initial+72) bytes →
    Advances boundary 112 u t → picked t
  setup : ∀ (outer : Bool) {s t}, picked s → stackPtr s = stackPtr initial-408 →
    Advances boundary (if outer then 8 else 12) s t →
    _root_.Crypto.StoreTrace (setupDecode outer) boundary s (if outer then 8 else 12)
      (fun a => (Stack.region initial 1264).Contains a.toNat) → picked t
  compress : ∀ (outer : Bool) {s hash block}, picked s → stackPtr s = stackPtr initial-408 →
    s.RIP = (if outer then 0x2000e1aa else 0x2000e154) →
    Compression.CompressCall outer initial s boundary hash block picked
  copy : ∀ {s t}, picked s → stackPtr s = stackPtr initial-408 → Advances boundary 20 s t →
    _root_.Crypto.StoreTrace copyDecode boundary s 20 (fun a => (Stack.region initial 1264).Contains a.toNat) → picked t

theorem run_with [Bindings] {initial s : RamState} {boundary : ReturnBoundary}
    {digest : ByteArray}
    (pre : CalleePre initial boundary 0x2000dd90 144 176 1264)
    (state : Suffix.State initial boundary s) (rip : s.RIP = 0x2000e0c0)
    (digestBytes : (MemoryRegion.mk (stackPtr initial - 192).toNat 32).HasBytes s.external digest)
    (keyBytes : (MemoryRegion.mk (stackPtr initial - 336).toNat 64).HasBytes
      s.external (HMAC.keyBlock digest))
    (picked : RamState → Prop) (start : picked s) {setupDecode copyDecode}
    (walker : Runner initial boundary picked setupDecode copyDecode) :
    ∃ t, picked t ∧ Suffix.State initial boundary t ∧ t.RIP = 0x2000e240 ∧
      (MemoryRegion.mk (stackPtr initial - 192).toNat 32).HasBytes t.external digest ∧
      RekeyedAt t (stackPtr initial - 120) digest := by
  let p := base .hmac initial
  have readable {q : RamState} (current : Suffix.State initial boundary q) (offset len : Nat)
      (bound : offset + len ≤ 416) : MemReadable q (p + BitVec.ofNat 64 offset) len := by
    have sp : stackPtr q = p := current.rsp
    simpa only [sp] using local_readable .hmac pre current.running sp offset len bound
  have bounds : 344 ≤ p.toNat ∧ p.toNat + 408 + 8 < 2^32 := by
    have sp : stackPtr s = p := state.rsp
    simpa only [sp, Common.StreamPadding.Variant.frame] using local_bounds .hmac pre sp
  have key : (MemoryRegion.mk (p + 72).toNat 64).HasBytes s.external (HMAC.keyBlock digest) := by
    have address : p + 72 = stackPtr initial - 336 := local_address .hmac pre 72 (by decide)
    rw [address]
    exact keyBytes
  obtain ⟨a, pickedA, stateA, ripA, frameA, _, innerA⟩ :=
    pad_with false pre state rip key picked (walker.pad false start rip)
  obtain ⟨b, runB, traceB, stateB, ripB, destinationB, sourceB, countB, frameB, setupB⟩ :=
    setup_observed false pre stateA ripA _ (walker.setupRows false)
  have pickedB := walker.setup false pickedA stateA.rsp runB traceB
  have spA : rspOf a = p := stateA.rsp
  have spB : stackPtr b = p := stateB.rsp
  obtain ⟨ivB, lengthB, regsB⟩ := Words.setup_false_words setupB
    (by rw [spA]; exact readable stateB 248 40 (by decide))
  rw [spA] at ivB lengthB
  have keptB := setup_preserves false setupB 72 64 (by decide) (by decide)
  rw [spA] at keptB
  have innerB := preserved_bytes keptB innerA
  obtain ⟨c, pickedC, stateC, ripC, frameC, abiC, narrowC, hashC⟩ :=
    compress_with false pre stateB ripB destinationB sourceB countB
      (by rw [spB]; exact innerB)
      (by rw [spB]; exact ivB) picked (walker.compress false pickedB stateB.rsp ripB)
  rw [spB] at narrowC hashC
  have keptC := compress_preserves p 248 narrowC bounds
  have innerC := preserved_bytes (keptC 72 64 (by decide) (by decide) (by decide)) innerB
  obtain ⟨d, pickedD, stateD, ripD, frameD, paddingD, outerD⟩ :=
    pad_with true pre stateC ripC innerC picked (walker.pad true pickedC ripC)
  change (MemoryRegion.mk (p + 72).toNat 64).HasBytes d.external
    (HMAC.xorPad (HMAC.xorPad (HMAC.keyBlock digest) 0x36) 0x6a) at outerD
  rw [outer_pad] at outerD
  obtain ⟨e, runE, traceE, stateE, ripE, destinationE, sourceE, countE, frameE, setupE⟩ :=
    setup_observed true pre stateD ripD _ (walker.setupRows true)
  have pickedE := walker.setup true pickedD stateD.rsp runE traceE
  have spD : rspOf d = p := stateD.rsp
  have spE : stackPtr e = p := stateE.rsp
  obtain ⟨ivE, lengthE⟩ := Words.setup_true_words setupE
    (by rw [spD]; exact readable stateE 8 40 (by decide))
    ((regsB.of_saved abiC.1).of_saved (pad_saved paddingD))
  rw [spD] at ivE lengthE
  have keptE (off len : Nat) (bound : off + len ≤ 416) (afterSlot : 48 ≤ off) :
      (Component.mem (p + BitVec.ofNat 64 off) len).Agrees d e := by
    simpa only [spD] using setup_preserves true setupE off len bound (.inr afterSlot)
  have outerE := preserved_bytes (keptE 72 64 (by decide) (by decide)) outerD
  obtain ⟨f, pickedF, stateF, ripF, frameF, _, narrowF, hashF⟩ :=
    compress_with true pre stateE ripE destinationE sourceE countE
      (by rw [spE]; exact outerE) (by rw [spE]; exact ivE) picked (walker.compress true pickedE stateE.rsp ripE)
  rw [spE] at narrowF hashF
  have keptF := compress_preserves p 8 narrowF bounds
  have keptD := pad_preserves p paddingD
  have preservedInner (off len : Nat) (bound : off + len ≤ 416) (afterPad : 136 ≤ off) :
      (Component.mem (p + BitVec.ofNat 64 off) len).Agrees c f := by
    intro i hi
    exact ((keptF off len bound (by decide) (.inr (by omega))) i hi).trans
      (((keptE off len bound (by omega)) i hi).trans
        ((keptD off len bound (.inr afterPad)) i hi))
  obtain ⟨t, runT, traceT, stateT, ripT, frameT, copied⟩ := copy_observed pre stateF ripF _ walker.copyRows
  have pickedT := walker.copy pickedF stateF.rsp runT traceT
  have spF : rspOf f = p := stateF.rsp
  have packed := Words.copy_words (key := digest) copied
    (by rw [spF]; exact readable stateT 288 80 (by decide))
    (by rw [spF, compressBlocks_single _ _ (HMAC.xorPad_keyBlock_size _ _)]
        exact Hkdf.Proofs.Common.hashState_of_bytes hashC
          (preservedInner 248 32 (by decide) (by decide)))
    (by rw [spF]
        exact (agrees_loadBytes (preservedInner 280 8 (by decide) (by decide))).trans
          ((agrees_loadBytes (keptC 280 8 (by decide) (by decide) (by decide))).trans lengthB))
    (by rw [spF, compressBlocks_single _ _ (HMAC.xorPad_keyBlock_size _ _)]
        exact hashF)
    (by rw [spF]
        exact (agrees_loadBytes (keptF 40 8 (by decide) (by decide) (by decide))).trans lengthE)
  have frame := memoryWriteFrame_trans
    (memoryWriteFrame_trans
      (memoryWriteFrame_trans
        (memoryWriteFrame_trans
          (memoryWriteFrame_trans
            (memoryWriteFrame_trans frameA frameB) frameC) frameD) frameE) frameF) frameT
  refine ⟨t, pickedT, stateT, ripT, digest_after pre frame digestBytes, ?_⟩
  have address : p + 288 = stackPtr initial - 120 := local_address .hmac pre 288 (by decide)
  rwa [spF, address] at packed

theorem run [Bindings] {initial s : RamState} {boundary : ReturnBoundary}
    {digest : ByteArray}
    (pre : CalleePre initial boundary 0x2000dd90 144 176 1264)
    (state : Suffix.State initial boundary s) (rip : s.RIP = 0x2000e0c0)
    (digestBytes : (MemoryRegion.mk (stackPtr initial - 192).toNat 32).HasBytes s.external digest)
    (keyBytes : (MemoryRegion.mk (stackPtr initial - 336).toNat 64).HasBytes
      s.external (HMAC.keyBlock digest)) :
    ∃ t, Suffix.State initial boundary t ∧ t.RIP = 0x2000e240 ∧
      (MemoryRegion.mk (stackPtr initial - 192).toNat 32).HasBytes t.external digest ∧
      RekeyedAt t (stackPtr initial - 120) digest := by
  obtain ⟨t,_,post⟩ := run_with pre state rip digestBytes keyBytes (fun _ => True) trivial
    (setupDecode := fun _ _ => some [])
    (copyDecode := fun _ => some []) (by
      constructor
      · intro outer
        exact (_root_.Crypto.BlockRow.ignore (Stages.setupRows outer)).checked
      · exact (_root_.Crypto.BlockRow.ignore Stages.copy_runRows).checked
      · intros; trivial
      · intros; trivial
      · intro outer s hash block _ _ _ c _ _ _ _ _ sha
        obtain ⟨t,res⟩ := compression_correct sha
        exact ⟨t,trivial,res⟩
      · intros; trivial)
  exact ⟨t,post⟩

end Hkdf.Proofs.Standard.Finalize.Suffix.Rekey
