import P256.Proofs.PublicKeyWrapper.State
import P256.Proofs.Program.ScalarFrame.Memory

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.Common.Instructions

variable [Bindings] {initial s : RamState} {input : ByteArray} {slices : Array Input}

theorem State.stack_readable (state : State initial s 344)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    {off len : Nat} (bound : off + len ≤ 344) :
    MemReadable s (stackPtr s + BitVec.ofNat 64 off) len := by
  rw [ScalarFrame.scalar_stack_address state.rsp (by decide) (by omega)]
  exact readable_of_grow (stack_sub_readable call.stackAvailable.1 (by change _ ≤ 3832; omega) (by omega))
    state.allocated

theorem State.stack_writable (state : State initial s 344)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    {off len : Nat} (bound : off + len ≤ 344) (positive : 0 < len) :
    CrossPageStore.Writable s (stackPtr s + BitVec.ofNat 64 off) len := by
  have readable := state.stack_readable call bound
  refine ⟨readable, tables_of_not_reserved positive readable.low ?_⟩
  intro i hi reserved
  apply (call.separation.2 (callStack secretKeyPublicKey initial) (by simp)).2
    _ ?_ (.inr reserved)
  rw [ScalarFrame.scalar_stack_address state.rsp (by decide) (by omega)]
  exact stack_component_within call.stackAvailable.1 (by change _ ≤ 3832; omega) (by omega) ⟨i,hi,rfl⟩

theorem State.stack_code (state : State initial s 344)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    {off len codeOffset codeLen : Nat} (bound : off + len ≤ 344)
    (codeBound : codeOffset + codeLen ≤ 118431) :
    RangeApart (stackPtr s + BitVec.ofNat 64 off) len
      (Extracted.textAddress + BitVec.ofNat 64 codeOffset) codeLen := by
  intro i hi j hj eq
  apply (call.separation.2 (callStack secretKeyPublicKey initial) (by simp)).2
    (stackPtr s + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
  · rw [ScalarFrame.scalar_stack_address state.rsp (by decide) (by omega)]
    exact stack_component_within call.stackAvailable.1 (by change _ ≤ 3832; omega) (by omega) ⟨i,hi,rfl⟩
  · apply Or.inl
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inProgram_of_textOffset (codeOffset+j) (by omega)

end P256.Proofs.PublicKeyWrapper
