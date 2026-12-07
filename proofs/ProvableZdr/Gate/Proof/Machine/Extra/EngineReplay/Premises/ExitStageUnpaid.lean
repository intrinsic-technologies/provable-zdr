import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitUnpaid
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.SinkReaderHeld
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.EngineReleaseFiles
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkTurn
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- Advance the outstanding standalone exit stage with the joint exit reply. -/
theorem exitStageUnpaid : Src.ExitStageUnpaidSrc :=
  Src.exitStageUnpaidOf (Sub.KfFields.SinkTurn.parentTurnKeepsSink sinkReaderHeld) engineReleaseFiles
    Engine.prefixConfined

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
