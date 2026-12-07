import P256.Proofs.Field.Inverse.Tail.Support
import P256.Proofs.Field.Inverse.Tail.SecondZero
import P256.Proofs.Field.Inverse.Tail.ZeroState

set_option autoImplicit false

open P256.Proofs.Program (CalleePre)

namespace P256.Proofs.Field.Inverse.SecondZero

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs P256.Proofs.Program
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)

theorem zero_stage_with_zero_exact [Bindings] {s t : RamState} {boundary : ReturnBoundary} {beta : Nat}
    (pre : Pre s boundary) (state : FrameState s t)
    (rip : t.RIP = 0x1141c2) (input : Nat256At t (stackPtr s - 128) beta) :
    ∃ u, Advances boundary 5 t u ∧ FrameState s u ∧ u.RIP = 0x1141ea ∧
      Nat256At u (stackPtr s - 128) beta ∧
      Nat256At u (stackPtr s - 168) 0 ∧
      AgreesExcept (zeroComponents t 72) t u := by
  obtain ⟨u,run,ready,_,effect⟩ := select_zero_exact boundary pre.outerBoundary t
    (readyToStep state.machine state.bindingsSupported) (select_zero_code state.loaded)
    (selectZeroPre_of_frame pre state rip)
  have agrees : AgreesExcept (zeroComponents t 72) t u := by
    simpa [zeroComponents, selectZeroEffect, Effect.components, stackPtr, gprIndex] using effect.agrees
  have state1 := zero_frame pre state ready (by decide : 72<152) agrees
  have addr : stackPtr t + 40#64 = stackPtr s - 128 := by
    rw [state.rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have output := zero_candidate (source := 40) (by decide) agrees (by rw [addr]; exact input)
  rw [addr] at output
  have zero : Nat256At u (stackPtr s - 168) 0 := by
    apply nat256At_zero_limbs
    · intro i hi
      exact effect.agrees.grow _ (state.allocated _
        ((P256.Proofs.Program.stack_sub_readable pre.stack
          (offset := 168) (len := 32) (by decide) (by decide)).mem i hi))
    · have words := effect.writes.2
      change memLoad u.external (stackPtr t + 0) 64 = 0 ∧
        memLoad u.external (stackPtr t + 8) 64 = 0 ∧
        memLoad u.external (stackPtr t + 16) 64 = 0 ∧
        memLoad u.external (stackPtr t + 24) 64 = 0 at words
      rw [state.rsp] at words
      exact words
  exact ⟨u,run,state1,effect.rip,output,zero,agrees⟩

end P256.Proofs.Field.Inverse.SecondZero
