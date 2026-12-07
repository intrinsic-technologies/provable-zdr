import ProvableZdr.Gate.Proof.Sub.ChildExec.NotifyExitOrigin
import ProvableZdr.Gate.Proof.Sub.ChildExec.OutcomeChannels

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser

/-- The deferred exit uses the same pre-exec facts and reader as childOutcome_of_channels. -/
theorem notifyExitOrigin_of_reporter (reporter : ReporterExitOrigin) : NotifyExitOrigin := by
  have frame : Sub.Pid1OpenSites.Pid1FdsFrame := fun inv mi =>
    KernelFrame.pid1Fds_frame_at inv mi
      (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)
  intro h s w idx q tid status prior fork suffix c inv
  exact notifyExitOrigin_of_facts (fun before => before.sourceFacts) KfSigkill.preExecNoTrap
    (childWriteReader_of_frame frame KfSigkill.childWriteFd) reporter inv

end ProvableZdr.Gate.Proof.Sub.ChildExec
