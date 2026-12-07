import ProvableZdr.Gate.Proof.Sub.ChildExec.LaunchPostFork
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.SocketCloseBeforeFork
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.AfterLast

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser

/-- At each saved socket close, the invariant supplies the source history for
the close classifier. Only the output pipe's unread suffix is needed. -/
theorem launchOther_of_suffix (suffix : PostForkAttempts.OutputUnreadSuffix)
    (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (inv : Invariant installed h s w) (net : NetworkDecision d = false)
    (gate : engineTurn s d = false) (site : gateSite h s d = .launch)
    (covered : ¬ GateCase.Covered h s d) : GatePost .launch h s w d :=
  launchOther_of_unread (fun atClose call nr =>
    ChildReadEnds.lastSocketCloseBeforeFork_of_source atClose atClose.sourceFacts call nr)
    suffix h s w d inv net gate site covered

end ProvableZdr.Gate.Proof.Sub.ChildExec
