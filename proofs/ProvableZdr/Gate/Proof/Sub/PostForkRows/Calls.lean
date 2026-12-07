import ProvableZdr.Gate.Proof.Sub.PostForkRows.ForkSite
import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sampled
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Fork
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Wait
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Kill
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Read
import ProvableZdr.Gate.Proof.Machine.Cut.LowPagesStep
import ProvableZdr.Gate.Proof.Sub.KfFields.ReplyLowAbsent

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser Pid1OpenSites Pid1OpenSites.Launch

/-- Post-fork launch calls from the saved fork site and the child output-read transport. -/
theorem postForkCalls_of_fork_read (forkSite : ForkSite) (read : SinkReadAttempts) : PostForkCalls := by
  have p := Pid1Entries.mainStackPremises
  have start : LaunchStarting := launchStarting_ofK MTruncate.ReqEntry.launchReqEntryArrival
    (fun inv => Kept.parts_of_inv inv) p.coverage p.onlyStart p.replyFrame p.resumeFrame p.liveFrames p.retAligned
    p.visibleKept p.machine Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen
  intro h s w d u es c inv mi site ran seen who post
  exact HandlerWalks.postForkCalls_of (ChildAssembly.launchActive_wired start) ChildAssembly.postForkNumbers_wired forkSite
    parentCloseSite (PhaseWindows.sleepSite_closed start Pid1Prov.outputSpill) ChildAssembly.waitSite
    markerReadSite outputReadSite closeSampled PostForkAttempts.forkAttempts PostForkAttempts.killAttempts
    PostForkAttempts.waitAttempts read (fun inv => inv.sourceFacts) childStepHiddenParentFrame
    (fun pre inv mi ran => Cut.lowPagesClear_step KfFields.replyLowAbsent
      (fun old m => ⟨old.sourceFacts.extra.prefixData m, _, old.sourceFacts.extra.pid1Writes.resume⟩) pre inv mi ran) (fun inv mi ran => machineInv_step inv mi ran)
    Pid1Prov.outputSpill inv mi site ran seen who post

/-- The four saved sites and the fork, kill and wait transports determine the launch calls
once the child's output read is transported. -/
theorem postForkCalls_of_read (read : SinkReadAttempts) : PostForkCalls :=
  postForkCalls_of_fork_read forkSite read

end ProvableZdr.Gate.Proof.Sub.PostForkRows
