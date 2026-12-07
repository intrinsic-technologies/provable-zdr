import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupWalk
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CurrentInput
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- An accepted joint `exit_group` reply has the standalone walk at the same call. -/
theorem exitGroupWalk : Src.ExitGroupWalkSrc :=
  Src.exitGroupWalk
    (fun inv src rec cur _ found phase _ _ =>
      Src.stdinAtCurrent Engine.prefixConfined inv src rec cur found (by simp [LinuxUser.Task.exitWork,phase]))
    Engine.prefixConfined

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
