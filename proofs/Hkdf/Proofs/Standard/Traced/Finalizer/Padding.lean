import Hkdf.Proofs.Standard.Finalize.StreamPadding

set_option autoImplicit false

/-! The finalizer's SHA padding with every block handed to the caller. -/

namespace Hkdf.Proofs.Standard.Finalize.StreamPadding

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.StreamPadding (Variant base writes)
open Hkdf.Proofs.Common.StreamPadding.Execution
open Hkdf.Proofs.Common.SHA256

theorem run_with [Bindings] {initial : RamState} {boundary : ReturnBoundary}
    {key message : ByteArray}
    (pre : CalleePre initial boundary 0x2000dd90 144 176 1264)
    (size : 64 + message.size < 2^61)
    (selected : RamState → Prop)
    (start : ∃ t, selected t ∧ Running initial boundary
        #v[registerRegion initial .rdi 176, Stack.region initial 1264] t ∧
      t.RIP = 0x2000ddb3 ∧ stackPtr t = stackPtr initial - 408 ∧
      t.regValue .rbx = initial.regValue .rdi ∧
      HmacAt t (stackPtr initial - 336) key message ∧
      (∀ i < 48, t.external[stackPtr initial - 40 + BitVec.ofNat 64 i]? =
        (Hmac.savedMemory initial)[stackPtr initial - 40 + BitVec.ofNat 64 i]?) ∧
      t.regValue .rbp = initial.regValue .rbp ∧
      t.MXCSR = initial.MXCSR ∧ t.FP87_Control = initial.FP87_Control)
    (walker : BlockRunner .hmac initial boundary 144 (fun _ s ↦ selected s))
    (loadDecode markDecode : RamState → Option (List Write))
    (loads : _root_.Crypto.BlockRow.Checked loadDecode (Hkdf.Proofs.Common.StreamPadding.Stages.loadRows .hmac))
    (marks : _root_.Crypto.BlockRow.Checked markDecode (Hkdf.Proofs.Common.StreamPadding.Stages.markRows .hmac))
    (prepare : ∀ {s a : RamState} {n : Nat}, selected s → s.RIP = 0x2000ddb3 →
      stackPtr s = stackPtr initial - 408 →
      PreparePath loadDecode markDecode .hmac boundary s a (HMAC.xorPad (HMAC.keyBlock key) 0x36 ++ message) n →
      Advances boundary n s a → selected a) :
    ∃ t, selected t ∧ Running initial boundary
        #v[registerRegion initial .rdi 176, Stack.region initial 1264] t ∧
      t.RIP = 0x2000df0d ∧ stackPtr t = stackPtr initial - 408 ∧
      t.regValue .rbx = initial.regValue .rdi ∧
      HashStateAt t (stackPtr initial - 272)
        (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash
          (bytePadding (HMAC.xorPad (HMAC.keyBlock key) 0x36 ++ message))) ∧
      HashStateAt t (stackPtr initial - 232)
        (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash
          (HMAC.xorPad (HMAC.keyBlock key) 0x5c)) ∧
      loadBytes t.external (stackPtr initial - 200) 8 = .ok 1 ∧
      (∀ i < 48, t.external[stackPtr initial - 40 + BitVec.ofNat 64 i]? =
        (Hmac.savedMemory initial)[stackPtr initial - 40 + BitVec.ofNat 64 i]?) ∧
      t.regValue .rbp = initial.regValue .rbp ∧
      t.MXCSR = initial.MXCSR ∧ t.FP87_Control = initial.FP87_Control := by
  obtain ⟨s, picked, running, rip, rsp, rbx, copied, saved, rbp, mxcsr, fcw⟩ := start
  have stream : StreamAt s (stackPtr s + 72)
      (HMAC.xorPad (HMAC.keyBlock key) 0x36 ++ message) := by
    rw [rsp, show stackPtr initial - 408 + 72 = stackPtr initial - 336 by bv_omega]
    exact copied.inner
  obtain ⟨_, t, _, pickedT, result⟩ := Common.StreamPadding.run_with .hmac pre running rsp rip stream
    (by simpa only [ByteArray.size_append, HMAC.xorPad_keyBlock_size] using size)
    (P := fun _ s ↦ selected s) (tick := 0) walker loadDecode markDecode loads marks
    (fun stages run ↦ prepare picked rip rsp stages run)
  have localAddress (offset : Nat) (bound : offset ≤ 408) :
      stackPtr s + BitVec.ofNat 64 offset =
        stackPtr initial - BitVec.ofNat 64 (408 - offset) := by
    rw [rsp]
    exact local_address .hmac pre offset bound
  have outerBytes := preserved pre rsp result.frame 176 40 (by decide) (by decide)
  have outerHash : HashStateAt t (stackPtr initial - 232)
      (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash
        (HMAC.xorPad (HMAC.keyBlock key) 0x5c)) := by
    apply Hkdf.Proofs.Common.hashState_of_bytes copied.outerHash
    intro i hi
    have same := outerBytes i (by omega)
    rw [localAddress 176 (by decide)] at same
    have source : stackPtr initial - 336 + 104 = stackPtr initial - 232 := by bv_omega
    rw [source]
    simpa only [Crypto.Compat.physical_read_ram, Nat.reduceSub, BitVec.ofNat_eq_ofNat] using same
  have outerCount : loadBytes t.external (stackPtr initial - 200) 8 = .ok 1 := by
    have same : (Component.mem (stackPtr initial - 200) 8).Agrees s t := by
      simpa only [localAddress 208 (by decide), Nat.reduceSub, BitVec.ofNat_eq_ofNat] using
        preserved pre rsp result.frame 208 8 (by decide) (by decide)
    rw [agrees_loadBytes same]
    have source : stackPtr initial - 336 + 136 = stackPtr initial - 200 := by bv_omega
    simpa only [source] using copied.outerBlocks
  have sameSaved : (Component.mem (stackPtr initial - 40) 48).Agrees s t := by
    simpa only [localAddress 368 (by decide), Nat.reduceSub, BitVec.ofNat_eq_ofNat] using
      preserved pre rsp result.frame 368 48 (by decide) (by decide)
  refine ⟨t, pickedT, result.running, result.rip, result.rsp.trans rsp, result.rbx.trans rbx,
    ?_, outerHash, outerCount, ?_, result.rbp.trans rbp, result.mxcsr.trans mxcsr,
    result.fcw.trans fcw⟩
  · simpa only [show BitVec.ofNat 64 Variant.hmac.hash = (136 : BitVec 64) from rfl,
      rsp, show stackPtr initial - 408 + 136 = stackPtr initial - 272 by bv_omega]
      using result.hashWords
  · intro i hi
    exact (sameSaved i hi).trans (saved i hi)

end Hkdf.Proofs.Standard.Finalize.StreamPadding
