import ProvableZdr.Gate.Proof.SiteCase

/-! Carrier-free pieces of `cut_arrival`: on a decision already discharged by a wire contract
(`GateCase.Covered`) the contract's effect carries the successor cut at the source cursor, and
the pending-header bound is a monitor fact kept by every quiet edge. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser

/-- A covered decision's quiet effect ends in the successor endpoint at the same cursor. -/
theorem cuts_of_covered {h s w d u es} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (covered : GateCase.Covered h s d) :
    MachineCuts installed (h ++ [Edge.mk s d u es]) u w := by
  have quiet := GateCase.quiet_of_covered inv covered
  unfold GateCase.Quiet at quiet
  rw [step] at quiet
  exact quiet.1.endpoint.memory

/-- A quiet edge keeps the monitor session, hence the pending-header bound. -/
theorem sendPending_quiet {h s d u es} (quiet : NoEmission h s d u es)
    (old : SendPendingCut installed h) : SendPendingCut installed (h ++ [Edge.mk s d u es]) :=
  old.frame (by rw [quiet.2.2.2.2])

end ProvableZdr.Gate.Proof.Cut
