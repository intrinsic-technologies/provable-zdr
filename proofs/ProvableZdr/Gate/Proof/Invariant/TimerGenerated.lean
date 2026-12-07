import ProvableZdr.Gate.Proof.Invariant.TimerPlatform
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import LinuxUserProofs.Generated.FpFrame

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem generated_frames : PlatformFrames := by
  refine ⟨FrameProofs.generatedPlatformFrame,?_⟩
  intro s u addr ok
  have frame := Generated.generated_fp_frame P s u addr ok
  exact ⟨frame.changes,frame.cursor⟩

end ProvableZdr.Gate.Proof.Timerfd
