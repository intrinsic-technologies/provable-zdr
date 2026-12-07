import ProvableZdr.Gate.Proof.Sub.PreExec.Setup
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Kept.ConfigWords
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyTaskFrame
import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageParts
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser Extra.ChildTrack ChildExecPath

theorem outside_kept : PathState.OutsideKept :=
  ExecIsolation.OutsideFrame.outsideKept_of ChildExec.ReplyFrames.replyTaskFrame_closed ChildExec.ExitFrames.exitFrame

theorem setup_case {h s w i} (inv : Invariant installed h s w) (src : SourceFacts h s) : RunCase .setup h s i :=
  setup_runs_of_source inv src (ForkWordSrc.of_row (Kept.configSpill_at_fork Pid1Prov.outputSpill))
    (ForkWordSrc.of_row (Kept.engineWord_at_fork Pid1Prov.outputSpill)) outside_kept

end ProvableZdr.Gate.Proof.Sub.PreExec
