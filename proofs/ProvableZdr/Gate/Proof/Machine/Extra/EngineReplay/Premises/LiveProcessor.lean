import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Live

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- A setup or reporter walk inside the gate image carries its processor. -/
theorem liveProcessor : Src.LiveProcessorSrc := by
  intro h s w tid p pre f tail ph inv src child cut birth alive walk tag inside
  exact Src.liveProcessorInside inv src child cut birth alive walk tag inside

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
