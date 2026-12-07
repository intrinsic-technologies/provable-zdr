import P256.Proofs.PublicKeyWrapper.Finish.Tail.State

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.Common.Instructions

variable [Bindings] {initial s : RamState} {input : ByteArray} {entry : BitVec 64}

theorem Copied.stack_readable (state : Copied initial s input entry) (pre : Pre initial)
    {off len : Nat} (bound : off+len ≤ 344) :
    MemReadable s (stackPtr s+BitVec.ofNat 64 off) len := by
  rw [ScalarFrame.scalar_stack_address (frameOffset := 344) state.rsp (by decide) (by omega)]
  exact readable_of_grow (stack_sub_readable pre.stack (by omega) (by omega)) state.allocated

theorem Copied.stack_writable (state : Copied initial s input entry) (pre : Pre initial)
    {off len : Nat} (bound : off+len ≤ 344) (positive : 0 < len) :
    CrossPageStore.Writable s (stackPtr s+BitVec.ofNat 64 off) len := by
  have hr := state.stack_readable pre bound
  refine ⟨hr,tables_of_not_reserved positive hr.low ?_⟩
  intro i hi hp
  apply pre.stackAvoids _ _ (.inr hp)
  rw [ScalarFrame.scalar_stack_address (frameOffset := 344) state.rsp (by decide) (by omega)]
  exact pre.stack_contains (by omega) (by omega) ⟨i,hi,rfl⟩

theorem Copied.stack_code (state : Copied initial s input entry) (pre : Pre initial)
    {off len codeOffset codeLen : Nat} (bound : off+len ≤ 344)
    (codeBound : codeOffset+codeLen ≤ 118431) :
    RangeApart (stackPtr s+BitVec.ofNat 64 off) len
      (Extracted.textAddress+BitVec.ofNat 64 codeOffset) codeLen := by
  intro i hi j hj eq
  apply pre.stackAvoids (stackPtr s+BitVec.ofNat 64 off+BitVec.ofNat 64 i) _ (.inl ?_)
  · rw [ScalarFrame.scalar_stack_address (frameOffset := 344) state.rsp (by decide) (by omega)]
    exact pre.stack_contains (by omega) (by omega) ⟨i,hi,rfl⟩
  · rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
    exact inProgram_of_textOffset (codeOffset+j) (by omega)

theorem Copied.output_writable (state : Copied initial s input entry) (pre : Pre initial) :
    CrossPageStore.Writable s (initial.regValue .rcx) 73 := by
  have hr := readable_of_grow (memoryRegion_memReadable pre.outputBounded pre.outputAllocated
    (Nat.le_refl _) (Nat.le_refl _)) state.allocated
  refine ⟨hr,tables_of_not_reserved (by decide) hr.low ?_⟩
  intro i hi hp
  exact pre.outputAvoids _
    (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hi) (.inr hp)

omit [Bindings] in
theorem Pre.output_code {initial : RamState} (pre : Pre initial) {offset len : Nat}
    (bound : offset+len ≤ 118431) :
    RangeApart (initial.regValue .rcx) 73 (Extracted.textAddress+BitVec.ofNat 64 offset) len := by
  intro i hi j hj eq
  apply pre.outputAvoids _
    (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hi)
  left
  rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
  exact inProgram_of_textOffset (offset+j) (by omega)

end P256.Proofs.PublicKeyWrapper.Finish
