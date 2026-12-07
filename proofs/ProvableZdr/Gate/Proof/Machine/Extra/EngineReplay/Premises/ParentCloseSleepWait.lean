import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ParentReply
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- PID 1 close, sleep, and wait replies preserve the current engine replay. -/
theorem parentCloseSleepWait : Src.ParentCloseSleepWaitSrc := Src.parentCloseSleepWait Engine.prefixConfined

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
