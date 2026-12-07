import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitParentClosed
import ProvableZdr.Gate.Proof.Sub.PostForkRows.Calls
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Control
import ProvableZdr.Gate.Proof.Sub.ChildExec.LaunchOther

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Sub.Pid1OpenSites.Launch

/-- The saved fork and parent control are recovered from their measured paths.
Only the last socket close and the unread output history remain. -/
theorem launchOther_of_unread (socketClose : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork)
    (suffix : PostForkAttempts.OutputUnreadSuffix)
    (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (inv : Invariant installed h s w) (net : NetworkDecision d = false)
    (gate : engineTurn s d = false) (site : gateSite h s d = .launch)
    (covered : ¬ GateCase.Covered h s d) : GatePost .launch h s w d :=
  launchOther_of_postFork socketClose (childEmitKeepsPid1 socketClose) freshProjectionDrain
    (PostForkRows.postForkCalls_of_read
      (PostForkAttempts.sinkReadAttempts_of_suffix PostForkRows.parentCloseSite suffix))
    h s w d inv net gate site covered

end ProvableZdr.Gate.Proof.Sub.ChildExec
