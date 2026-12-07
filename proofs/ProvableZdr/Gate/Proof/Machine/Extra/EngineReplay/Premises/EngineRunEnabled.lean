import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.HandlersWired
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineUserReady
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- A matched syscall entry permits each accepted joint reply on the standalone kernel: the
handler table at the site the run reaches. -/
theorem engineRunEnabled : Src.EngineRunEnabledSrc :=
  Src.engineRunEnabledWired Engine.prefixConfined engineUserReady

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
