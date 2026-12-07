import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Initialize
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Round.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Finish
import P256.Proofs.Projective.Multiply.Machine.Loop.Iterate
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Correct

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine Loop
attribute [local instance] bodyBindings

/-- Initialize the accumulator, process all 64 signed digits and return the resulting point. -/
theorem projectiveLoopRowsOf (doubleRows : DoubleRows) (multiply : Sec1.FieldMultiplyRows) : ProjectiveLoopRows := by
  intro points w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp cursor path base start reads contained
  obtain ⟨pre,input⟩ := start
  have stk := fun a hit => contained a (.inr hit)
  have tableCovered : v.Covers (registerRegion s .rsi 768) := reads _ (by simp)
  have digits : v.Covers (registerRegion s .rcx 65) := reads _ (by simp)
  obtain ⟨n0,t,run0,state0,p0⟩ := initializeAccumulator image v rc ep call machine valid fp cursor path pre stk
    tableCovered digits base lookupRows multiply input
  have ops := RoundWalk.steps image v rc ep call machine valid fp cursor path pre stk tableCovered digits lookupRows doubleRows multiply
  obtain ⟨n1,u,run1,p1,state1⟩ := iterate_rounds_tracked (atRow := fun j pc => P256At image v (tick+j) pc (fun _ => False))
    run0 (fun h p st bound => Round.round_correct_tracked ops h p pre input st bound) p0 state0 (n := 64) (by decide)
  have total := run0.trans run1
  exact finishRows image v rc ep call machine valid fp cursor path (Nat.le_add_right _ _) (path.trans total) pre state1
    stk (fun a hit => contained a (.inl hit)) rfl total p1

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
