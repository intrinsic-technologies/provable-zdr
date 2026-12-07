import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TransferWait
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- The exiting engine has private descriptors and a surviving external sink reader. -/
theorem engineReleaseFiles : Src.EngineReleaseFilesSrc := Src.engineReleaseFiles Engine.prefixConfined

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
