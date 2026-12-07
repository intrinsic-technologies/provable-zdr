import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchGate
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidSource

/-! `EngineSpaceValid` from the carried space validity, wired into `AdvanceSchedule`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser

/-- The current address space of every edge source is valid. -/
theorem engineSpaceValid : EngineSpaceValid :=
  fun inv src _ _ _ _ _ => Sub.KfFields.SpaceValid.engine_space_valid inv src

/-- `AdvanceSchedule` from `ExitingSink`, `EngineReleaseFiles` and
`GateChildQuiet`, with T1p, the image frame and the run facts of `replayStep`. -/
theorem advanceScheduleWiredFromSource (safe : Llama2c.PrefixConfined engineElf) (frame : SourceImageFrame) (retry : TrapRetryCore)
    (core : RunCore) (exitingSink : ExitingSink) (files : EngineReleaseFiles) (quiet : GateChildQuiet) :
    AdvanceSchedule :=
  advanceScheduleOfFromSource safe frame retry core exitingSink engineSpaceValid files quiet

end ProvableZdr.Gate.Proof.Extra.EngineReplay
