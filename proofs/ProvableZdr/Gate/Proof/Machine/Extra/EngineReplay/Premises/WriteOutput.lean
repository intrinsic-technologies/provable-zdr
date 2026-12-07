import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteOutput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.RecordedSite
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- A paired `write` or `writev` reply of the live engine re-establishes the stdout pipe relation. -/
theorem writeOutput : Src.WriteOutputSrc :=
  Src.writeOutputOfH0 Engine.prefixConfined recordedSite

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
