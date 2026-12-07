import ProvableZdr.Gate.Proof.Sub.GenModel.Walk
import X86Proofs.Core.Oracle

/-!
# Trap frames of the generated step

`TF.X86.Helpers.Step`: from a processor without a pending event, the generated step keeps no
pending event and leaves the processor in user mode whenever it traps the current task
(`Trap.PRel E`, `E` the trapped predicate of the external state), given the hooks do.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated

/-- The oracle read changes only the oracle. -/
theorem TF.X86.UNSPECIFIED {σ exception : Type} {size : Int} (E : σ → Prop) :
    Trap.SRel E Flags.none Flags.none (@_root_.X86.UNSPECIFIED σ exception size) := by
  intro F a _ inv
  have run : (@_root_.X86.UNSPECIFIED σ exception size) a =
      if 0 ≤ size then (Except.ok (a.oracle.take size.toNat).1, { a with oracle := (a.oracle.take size.toNat).2 })
      else (Except.error X86.Runtime.Error.assertionFailed, a) :=
    X86Proofs.unspecified_run a size
  rw [run]
  by_cases h : 0 ≤ size
  · simp only [h, ite_true]
    exact inv.of_user Trap.union_user
  · simp only [h, ite_false]
    exact inv.of_user Trap.union_user

end LinuxUserProofs.Generated

set_option Elab.async false

#gmpair_features lazy reader
#gmpair_trap LinuxUserProofs.Generated.TF
#gmpair_fix X86.Helpers.Handle_Exception
#gmpair X86.Helpers.Step
#gmpair_frame_off
