import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyTaskFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPathProgress

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate

/-- A live fork's absent, exiting or exec'd task cannot return to the pre-exec gate path. -/
theorem outsideKept : Sub.ChildExecPath.PathState.OutsideKept :=
  Sub.ExecIsolation.OutsideFrame.outsideKept_of
    Sub.ChildExec.ReplyFrames.replyTaskFrame_closed Sub.ChildExec.ExitFrames.exitFrame

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
