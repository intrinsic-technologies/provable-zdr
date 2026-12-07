import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineRunTrap
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- An engine run entering a trap preserves its replay at the successor. -/
theorem engineRunTrap : Src.EngineRunTrapSrc :=
  Src.engineRunTrapSrc Engine.prefixConfined

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
