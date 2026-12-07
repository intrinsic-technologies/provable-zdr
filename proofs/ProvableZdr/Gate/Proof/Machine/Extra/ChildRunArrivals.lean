import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackPreparedRun
import ProvableZdr.Gate.Proof.Machine.Extra

/-! Wrappers, gaps and traps for a selected child whose walk supplies the current operands. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Extra.ChildTrack

/-- Source-side evidence required by the run of a selected pre-exec child. -/
def PreExecRunOperands (h : List Edge) (s : KernelState) : Prop :=
  ∀ {tid}, tid ≠ pid1 → ∀ owner : KernelData.UserExecution s.external tid,
    childExecutable s tid ≠ some 4 →
      VM.CodeInSpace Img.image s.external owner.task.space ∧
      (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent s) ∧ RunOperandsAt h s tid

end Extra.ChildTrack

namespace ChildCases

end ChildCases
end ProvableZdr.Gate.Proof
