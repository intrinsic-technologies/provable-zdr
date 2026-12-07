import ProvableZdr.Gate.TraceProofs.ChildSem

/-! # The projection walk with `sem := childSem`

`ChildWalkCases` lists the obligations left between the finite decision walk
(`projection_of_decisions`, `walk_frames`) and the frozen replay conclusion, for the concrete
relation `childSem`. The selected-child obligation of `walk_frames` is split by the five
`SelectedDecision` classes, so each class is closed by its own adapter. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection ProvableZdr.Gate.Proof

/-- The walk relation of an engine run: its tid, both joint pipes, the standalone sink and the
model inode 7. -/
abbrev runSem (run : ChildRun) : ChildRelation :=
  childSem run.tid run.source run.sink soloPorts.sink 7

end ProvableZdr.Gate.FrameProofs
