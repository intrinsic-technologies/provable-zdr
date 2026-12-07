import P256.Proofs.PublicKeyWrapper.Compute.Tag.ReadPre

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem readBe_result_state [Bindings] {initial s t : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 352)
    (result : ReadBe.Result s t (returnBoundary initial) input)
    (destination : s.regValue .rdx = stackPtr initial - 176) : State initial t 344 := by
  have stack : Stack.Valid initial 3832 := call.stackAvailable.1
  have bounds := stack_bounds stack
  have sp : (stackPtr s).toNat = (stackPtr initial).toNat - 352 := by
    rw [state.rsp]; exact stack_sub_toNat stack (by decide)
  have dst : (s.regValue .rdx).toNat = (stackPtr initial).toNat - 176 := by
    rw [destination]; exact stack_sub_toNat stack (by decide)
  have memory : MemoryWriteFrame s t #v[workRegion initial] := by
    intro a ha
    apply result.frame a
    intro region hr hin
    apply ha (workRegion initial) (by simp)
    have hr' : region = registerRegion s .rdx 32 ∨ region = Stack.region s 128 := by
      simpa using hr
    change (stackPtr initial).toNat-3832 ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat-3832+3784
    rcases hr' with rfl | rfl
    · change (s.regValue .rdx).toNat ≤ a.toNat ∧ a.toNat < (s.regValue .rdx).toNat+32 at hin
      rw [dst] at hin
      constructor <;> omega
    · change (stackPtr s).toNat-128 ≤ a.toNat ∧
        a.toNat < (Stack.region s 128).start+(Stack.region s 128).size at hin
      rw [stack_region_end] at hin
      change (stackPtr s).toNat-128 ≤ a.toNat ∧ a.toNat < (stackPtr s).toNat+8 at hin
      rw [sp] at hin
      constructor <;> omega
  obtain ⟨n, previous⟩ := state.execution
  obtain ⟨fuel, run⟩ := result.execution
  refine ⟨⟨n+fuel,previous.trans run⟩,result.bindingsSupported,result.machine,result.loaded,
    result.directionFlag, ?_,
    (result.calleeSaved .rbx (by simp)).trans state.output,
    (result.calleeSaved .r14 (by simp)).trans state.capacity,
    (work_read stack memory (by decide)).trans state.savedRbx,
    (work_read stack memory (by decide)).trans state.savedR14,
    (work_read stack memory (by decide)).trans state.savedR15, ?_, ?_,
    fun a ha => result.allocated a (state.allocated a ha),
    memoryWriteFrame_trans state.frame (work_frame stack memory)⟩
  · have ht : stackPtr t = stackPtr s+8 := result.rsp
    rw [ht]
    rw [state.rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · have h := work_read stack memory (offset := 0) (by decide)
    simp only [BitVec.sub_zero] at h
    exact h.trans state.returnAddress
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (work_read stack memory (offset := 8) (by decide)).trans (state.otherRegisters .rbp (by simp))
    · exact (work_read stack memory (offset := 40) (by decide)).trans (state.otherRegisters .r12 (by simp))
    · exact (work_read stack memory (offset := 32) (by decide)).trans (state.otherRegisters .r13 (by simp))

end P256.Proofs.PublicKeyWrapper.Compute.Tag
