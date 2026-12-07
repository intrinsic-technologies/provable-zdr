import Hkdf.Proofs.Standard.Finalize.Suffix.Return.Payload
import Hkdf.Proofs.Standard.Finalize.Suffix.Return.Copy
import Hkdf.Proofs.Standard.Finalize.Suffix.Return.Epilogue
import Hkdf.Proofs.Standard.Finalize.Suffix.Rekeyed

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Finalize.Suffix.Return

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.SHA256

private theorem hmacAt_of_rekeyed_copy {s t : RamState} {src dest : BitVec 64} {key : ByteArray}
    (packed : RekeyedAt s src key)
    (copied : ∀ i < 80, t.external[dest + 64 + BitVec.ofNat 64 i]? =
      s.external[src + BitVec.ofNat 64 i]?)
    (tailLength : t.external[dest + 63]? = some 0) :
    HmacAt t dest key ByteArray.empty := by
  have field (offset i : Nat) (within : offset + i < 80) :
      t.external[dest + 64 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
        s.external[src + BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using copied (offset + i) within
  have counter (offset : Nat) (within : offset + 8 ≤ 80)
      (word : loadBytes s.external (src + BitVec.ofNat 64 offset) 8 = .ok 1) :
      loadBytes t.external (dest + 64 + BitVec.ofNat 64 offset) 8 = .ok 1 := by
    apply Bytes.loadBytes64
    intro i hi
    exact (field offset i (by omega)).trans (Memory.bytes_of_loadBytes64 word i hi)
  refine ⟨?_, ?_, ?_⟩
  · rw [ByteArray.append_empty]
    have size := HMAC.xorPad_keyBlock_size key 0x36
    apply (StreamAt.single_block_iff size).2
    refine ⟨?_, tailLength, ?_⟩
    · rw [← compressBlocks_single _ _ size]
      exact hashState_of_bytes packed.innerHash (fun i hi ↦ copied i (by omega))
    · simpa only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using
        counter 32 (by decide) packed.innerBlocks
  · apply hashState_of_bytes packed.outerHash
    intro i hi
    have h := field 40 i (by omega)
    change t.external[dest + 64 + 40 + BitVec.ofNat 64 i]? = _ at h
    rw [show dest + 64 + 40 = dest + 104 by bv_omega] at h
    exact h
  · simpa only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using
      counter 72 (by decide) packed.outerBlocks

theorem run_with [Bindings] {initial s : RamState} {boundary : ReturnBoundary}
    {digest : ByteArray} (pre : CalleePre initial boundary 0x2000dd90 144 176 1264)
    (state : Suffix.State initial boundary s) (rip : s.RIP = 0x2000e240)
    (digestBytes : (MemoryRegion.mk (stackPtr initial - 192).toNat 32).HasBytes s.external digest)
    (packed : RekeyedAt s (stackPtr initial - 120) digest)
    (picked : RamState → Prop) (decode : RamState → Option (List Write))
    (registered : _root_.Crypto.BlockRow.Checked decode Stores.rows)
    (stores : ∀ {u}, Advances boundary 9 s u →
      _root_.Crypto.StoreTrace decode boundary s 9 (_root_.Crypto.WritesByte (Stores.effect s).writes) → picked u)
    (copyBlock : ∀ {u a t}, picked u → u.RIP = 0x2000e273 → Advances boundary 4 u a →
      ReadyToStep a → ProgramLoaded a → Common.Instructions.RepMovsq.RepMovsqPre 0x2000e287 a →
      (rcx.read a).toNat = 10 → rsi.read a = stackPtr initial-120 → rdi.read a = initial.regValue .rdi+96 →
      Advances boundary 10 a t → picked t)
    (finish : ∀ {v u r t}, picked v → v.RIP = 0x2000e28a → Advances boundary 2 v u →
      stackPtr u = stackPtr initial-40 → Advances boundary 5 u r → (stackTop r).toNat < 2^32 →
      Advances boundary 1 r t → CalleeResult initial t boundary 176 1264 → picked t) :
    ∃ t, picked t ∧ CalleeResult initial t boundary 176 1264 ∧
      (registerRegion initial .rdi 32).HasBytes t.external digest ∧
      HmacAt t (initial.regValue .rdi + 32) digest ByteArray.empty := by
  have code := programText_slice (programLoaded_codeIn state.running.loaded)
    0xe240 Stores.bytes (by decide +kernel) (by decide +kernel)
  have outside : ∀ ip : Nat, 0x2000e240 ≤ ip → ip ≤ 0x2000e273 →
      (BitVec.ofNat 64 ip) ≠ boundary.rip := by
    intro ip low high
    apply boundary_ne_program pre.outerBoundary
    have inside := inProgram_of_textOffset (ip - 0x20000000) (by omega)
    have addr : Extracted.textAddress + BitVec.ofNat 64 (ip - 0x20000000) =
        BitVec.ofNat 64 ip := by
      calc
        _ = BitVec.ofNat 64 (0x20000000 + (ip - 0x20000000)) :=
          (BitVec.ofNat_add (n := 64) 0x20000000 (ip - 0x20000000)).symm
        _ = BitVec.ofNat 64 ip := congrArg (BitVec.ofNat 64) (by omega)
    exact addr ▸ inside
  obtain ⟨u, execution, ready, _, effect, trace⟩ := Stores.run_checked boundary outside decode registered s
    (supportedMachine_readyToStep state.running.machine) code (stores_pre pre state rip)
  have stateU := stores_state pre state execution ready effect
  have bytesU := stores_bytes pre state effect digestBytes
  have stackU := stores_stack pre state effect (depth := 120) (length := 80)
    (by decide) (by decide)
  have tailU := stores_tailLength pre state effect
  obtain ⟨v, pickedV, stateV, ripV, preserved, copied⟩ := copy_with pre stateU effect.rip picked
    (copyBlock (stores execution trace) effect.rip)
  obtain ⟨u1,r,t,release,rsp,pops,low,ret,result,memory⟩ := epilogue_exact pre stateV ripV
  refine ⟨t,finish pickedV ripV release rsp pops low ret result,result, ⟨bytesU.1, ?_⟩, hmacAt_of_rekeyed_copy packed ?_ ?_⟩
  · intro i
    have bound : i.val < 32 := by have h := bytesU.1; change digest.size = 32 at h; omega
    have same := preserved i.val (by omega)
    have original := bytesU.2 i
    simpa only [memory, registerRegion, BitVec.ofNat_add, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] using same.trans (by
        simpa only [registerRegion, BitVec.ofNat_add, BitVec.ofNat_toNat,
          BitVec.setWidth_eq] using original)
  · intro i hi
    rw [memory, show initial.regValue .rdi + 32 + 64 = initial.regValue .rdi + 96 by bv_omega]
    simpa only [Crypto.Compat.physical_read_ram, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
      (copied i hi).trans (stackU i hi)
  · rw [memory, show initial.regValue .rdi + 32 + 63 = initial.regValue .rdi + 95 by bv_omega]
    exact (preserved 95 (by decide)).trans tailU

theorem run [Bindings] {initial s : RamState} {boundary : ReturnBoundary}
    {digest : ByteArray} (pre : CalleePre initial boundary 0x2000dd90 144 176 1264)
    (state : Suffix.State initial boundary s) (rip : s.RIP = 0x2000e240)
    (digestBytes : (MemoryRegion.mk (stackPtr initial - 192).toNat 32).HasBytes s.external digest)
    (packed : RekeyedAt s (stackPtr initial - 120) digest) :
    ∃ t, CalleeResult initial t boundary 176 1264 ∧
      (registerRegion initial .rdi 32).HasBytes t.external digest ∧
      HmacAt t (initial.regValue .rdi + 32) digest ByteArray.empty := by
  obtain ⟨t,_,post⟩ := run_with pre state rip digestBytes packed (fun _ => True) _
    (_root_.Crypto.BlockRow.ignore Stores.rows).checked (by intros; trivial) (by intros; trivial) (by intros; trivial)
  exact ⟨t,post⟩

end Hkdf.Proofs.Standard.Finalize.Suffix.Return
