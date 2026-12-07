import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.RecordedSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRawFrames
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser

/-- H0. A recorded source whose engine has a pending call is a paired syscall site. -/
def RecordedSiteSrc : Prop :=
  ∀ {run loaded j s t e}, RecordedReplySource run loaded j s → j.external.current = some run.tid →
    j.external.task? run.tid = some t → t.phase = .syscall e →
    ∃ st, ChildSyscallSiteSrc run loaded j s t st e

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- H0: the paired syscall site at every recorded pending engine call. -/
theorem recordedSite : Src.RecordedSiteSrc :=
  Src.recordedSiteSrc (Src.soloSiteRepliesOf Src.soloRawFileFrames) Engine.prefixConfined

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
