import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Llama2c.ZeroDataRetention

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- Engine-side readiness of the exhausted standalone prefix on the gate pins:
`Llama2c.engine_user_ready`. -/
theorem engineUserReady : Src.EngineUserReadySrc := ProvableZdr.Llama2c.engine_user_ready

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
