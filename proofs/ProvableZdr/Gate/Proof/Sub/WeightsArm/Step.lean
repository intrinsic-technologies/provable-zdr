import ProvableZdr.Gate.Proof.Sub.WeightsArm.StepCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # `WeightsArmSite`

`WInv` at every reachable state, with the engine's parts from the invariant; and the theorem.
The step and the induction are `StepCore.lean`'s, which takes the parts as premises. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.WeightsArm

open Sub.Kept
open LinuxUser.Machine (ThreadContext)

theorem winv_of_inv {h s w} (inv : Invariant installed h s w) : WInv h s :=
  winv_of_parts inv (parts_of_inv inv) (past_of_inv inv)

/-- At `0x400e2a`, the WEIGHTS arm's last instruction, the site is `.weights`. -/
theorem weightsArmSite : ∀ {h s w}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x400e2a → siteAt h s = .weights := by
  intro h s w inv sel pc
  exact (winv_of_inv inv).arm _ (here_capture sel) (by rw [capture_rip, pc]; decide)

end Sub.WeightsArm
end ProvableZdr.Gate.Proof
