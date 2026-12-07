import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExecLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillFrameProof
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExecKeep
import ProvableZdr.Gate.Proof.Sub.KfSigkill.DflSteps

/-! # `KillFrame` and `ExecLiveSrc`, assembled

`KillFrame`: reply edges (`KillReply.reply_killStep`, with `sigkillDfl_handler`) and every other
decision (`KillFrameProof`). `ExecLiveSrc`: `Pid1ResumeOthers` (`ResumeOthersProof`), `ExecKeep`,
`SigkillDflBoot`/`SigkillDflStep` (`DflFrame`, `DflSteps`) and `KillFrame`. What is left is
`ImageFrame`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser

/-- **KillFrame.** Every accepted edge from a held source is a `KillStep` for a present gate copy. -/
theorem killFrame : KillFrame :=
  killFrame_of_reply fun inv held archive dfl other present gate step =>
    reply_killStep sigkillDfl_handler inv held archive dfl other present gate step

end ProvableZdr.Gate.Proof.KfSigkill
