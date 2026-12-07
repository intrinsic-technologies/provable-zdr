import P256.Proofs.PublicKeyWrapper.Finish.Interface
import P256.Proofs.PublicKeyWrapper.Memory

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

structure Pre (initial : RamState) : Prop where
  stack : Stack.Valid initial 3832
  outputBounded : (registerRegion initial .rcx 73).Bounded
  outputAllocated : (registerRegion initial .rcx 73).Allocated initial.external
  separated : (registerRegion initial .rcx 73).Disjoint (Stack.region initial 3832)
  outputAvoids : (registerRegion initial .rcx 73).Avoids (fun a => InProgram a ∨ InPageTables a)
  stackAvoids : (Stack.region initial 3832).Avoids (fun a => InProgram a ∨ InPageTables a)
  capacity : 73 ≤ (initial.regValue .r8).toNat

set_option maxRecDepth 16384 in
theorem pre_of_call [Bindings] {initial : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (size : (Keys.publicKeyOfSecret #[input]).size = 65) : Pre initial := by
  have eq : outputRegion secretKeyPublicKey initial [input] = registerRegion initial .rcx 73 := by
    change registerRegion initial .rcx (8 + (Keys.publicKeyOfSecret #[input]).size) = _
    rw [size]
  have valid := call.outputInMemoryIfAccepted rfl
  have sep := call.outputSeparationIfAccepted rfl
  change (outputRegion secretKeyPublicKey initial [input]).start ≠ 0 ∧
    (outputRegion secretKeyPublicKey initial [input]).Bounded ∧
    (outputRegion secretKeyPublicKey initial [input]).Allocated initial.external at valid
  rw [eq] at valid sep
  refine ⟨call.stackAvailable.1, valid.2.1, valid.2.2, ?_,
    (sep.2 (registerRegion initial .rcx 73) (Vector.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩)).2, call_stack_avoids call, ?_⟩
  · intro a ha hb
    exact sep.1 (i := ⟨0, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
      a ha (stack_contains_callStack hb)
  · have h := call.outputSufficesIfAccepted rfl
    change 8 + (Keys.publicKeyOfSecret #[input]).size ≤ _ at h
    simpa only [size] using h

theorem Pre.stack_contains {initial : RamState} (pre : Pre initial)
    {off len : Nat} {a : BitVec 64} (bound : off ≤ 3832) (endBound : len ≤ off+8)
    (covered : (Component.mem (stackPtr initial - BitVec.ofNat 64 off) len).Covers a) :
    (Stack.region initial 3832).Contains a.toNat := by
  obtain ⟨i,hi,rfl⟩ := covered
  apply memoryRegion_contains_add pre.stack.1 (len := len) _ _ hi
  · rw [stack_sub_toNat pre.stack bound]
    change (stackPtr initial).toNat - 3832 ≤ (stackPtr initial).toNat - off
    omega
  · rw [stack_region_end,stack_sub_toNat pre.stack bound]
    have := stack_bounds pre.stack
    omega

theorem Pre.output_contains {initial : RamState} (pre : Pre initial)
    {off len : Nat} {a : BitVec 64} (bound : off+len ≤ 73)
    (covered : (Component.mem (initial.regValue .rcx + BitVec.ofNat 64 off) len).Covers a) :
    (registerRegion initial .rcx 73).Contains a.toNat := by
  obtain ⟨i,hi,rfl⟩ := covered
  have low : (initial.regValue .rcx).toNat+73 < 2^32 := pre.outputBounded
  change (initial.regValue .rcx).toNat ≤ _ ∧ _ < (initial.regValue .rcx).toNat+73
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  constructor <;> omega

theorem Pre.output_apart_stack {initial : RamState} (pre : Pre initial)
    {off len outOff outLen : Nat} (bound : off ≤ 3832) (endBound : len ≤ off+8)
    (outBound : outOff+outLen ≤ 73) :
    RangeApart (initial.regValue .rcx + BitVec.ofNat 64 outOff) outLen
      (stackPtr initial - BitVec.ofNat 64 off) len := by
  intro i hi j hj eq
  exact pre.separated _ (pre.output_contains outBound ⟨i,hi,rfl⟩)
    (eq.symm ▸ pre.stack_contains bound endBound ⟨j,hj,rfl⟩)

end P256.Proofs.PublicKeyWrapper.Finish
