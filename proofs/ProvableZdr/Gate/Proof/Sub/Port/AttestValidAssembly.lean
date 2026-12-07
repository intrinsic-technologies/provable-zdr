import ProvableZdr.Gate.Proof.Sub.Port.AttestReturnValid
import ProvableZdr.Gate.Proof.Sub.Port.AttestMonitorAlign
import ProvableZdr.Gate.Proof.Sub.Port.AttestDrawSite

/-! # Assembly of `AttestReturnValid MachineInv` (Sub-goal D)

Combines:
* `attest_return_valid_of_request_alignment` (`AttestReturnValid.lean`),
* `attest_drawing_prefix` (`AttestMonitorAlign.lean`, Sub-goal C),
* `AttestDrawSite.attest_no_early_draw` (`AttestDrawSite.lean`, Sub-goal B), and
* `aligned_of_drawing_prefix` (`AttestMonitorAlign.lean`)

to close `AttestReturnValid MachineInv` from the explicit named premises
(`AttestSiteSteps`, `AttestReturnPhase`, `AttestIoctlNsmOk`, `Pid1HandlerPremises`,
`ReachedMachineInv`, `GateTransferCoverage`, `Pid1VisibleKept`, `Pid1LiveFramesOwn`,
`Pid1RetAlignedOwn`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- `AttestReturnValid MachineInv` assembled from the named ATTEST and machine premises. -/
theorem attest_return_valid_of_premises
    (census : AttestSiteSteps MachineInv)
    (phase : AttestReturnPhase MachineInv)
    (ioctls : AttestIoctlNsmOk MachineInv)
    (handlers : Census.Pid1HandlerPremises)
    (machine : Census.ReachedMachineInv)
    (cov : CallSetup.GateTransferCoverage)
    (visibleKept : Census.Pid1VisibleKept)
    (liveFrames : Coverage.Pid1LiveFramesOwn)
    (retAligned : Receive.Pid1RetAlignedOwn) :
    AttestReturnValid MachineInv := by
  refine attest_return_valid_of_request_alignment census phase ioctls ?_
  intro h s w d u es c nonce key pk edge n16
  dsimp only
  intro hch hsk hpk
  have hEarly : EarlyAtt (monAt installed h).session.phase := by
    rcases phase edge with ⟨k, hp⟩ | ⟨c0, n0, hp⟩
    · exact .inr ⟨k, hp⟩
    · exact .inl ⟨c0, n0, hp⟩
  obtain ⟨pre, later, nonce0, hsplit, hdraw0, hallAtt, hchal⟩ := attest_drawing_prefix hEarly
  have hnonceEq : nonce = nonce0 := hchal [⟨s, d, u, es⟩] nonce hch
  subst hnonceEq
  have hnoEarly : (rxAt installed pre).draws = [] :=
    AttestDrawSite.attest_no_early_draw census phase handlers machine cov visibleKept
      liveFrames retAligned edge.inv hsplit hallAtt
  exact aligned_of_drawing_prefix hsplit hdraw0 hnoEarly hEarly edge.call n16 hsk hpk

end ProvableZdr.Gate.Proof
