import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadPhase
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.MainStack
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle

/-! # The entry leaves and `ReadSitePhase` from the walk

`Receive.LoadEntry`, `Receive.WeightsEntry` and `ReadSitePhase` from the read-section walk
(`WalkGoal`) and the external premises. What is proved in this directory is already filled
in: the idle frame (`idleFrame`), the read edge up to its kernel inputs (`readEdge_of`) and the
main frame's stack pointer (`MainStackPremises`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The read edge from the kernel facts of a PID-1 `read` at the read site. -/
theorem readEdge_of_frames (classified : ReadCallClassified) (frame : ReadReplyFrame)
    (control : ReadSiteControl) (bss : ReadBssFrame) (buffer : ReadSiteBuffer)
    (stack : MainStackPremises) : ReadEdge :=
  readEdge_of classified frame control bss buffer (rspAtHeaderRead_of stack)

theorem loadEntry_of_walk (walk : WalkGoal) (edge : ReadEdge) : Receive.LoadEntry :=
  loadEntry_of_arrival (walk idleFrame edge).1

theorem weightsEntry_of_walk (walk : WalkGoal) (edge : ReadEdge) (files : WeightsFileAtRecord)
    (stack : MainStackPremises) : Receive.WeightsEntry :=
  weightsEntry_of_arrival (walk idleFrame edge).2.1 files (weightsMainStack_of stack)

end ProvableZdr.Gate.Proof.Pid1Entries
