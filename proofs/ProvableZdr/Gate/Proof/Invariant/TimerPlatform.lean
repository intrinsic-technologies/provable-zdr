import ProvableZdr.Gate.Proof.Invariant.TimerFp
import ProvableZdr.Gate.Proof.Invariant.TimerRunAll
import ProvableZdr.Gate.Proof.Invariant.TimerScheduleAll

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser

/-- The instruction and FXSAVE64 frames at the generated platform bindings. -/
structure PlatformFrames : Prop where
  instruction : Files.GeneratedPlatformFrame
  fxsave : FpPlatformFrame P

theorem PlatformFrames.run (frames : PlatformFrames) {s u i es}
    (process : Pid1ProcessFacts s.external) (old : NoTimerfd s.external)
    (step : Engine.step P s (.run i) = .next u es) : NoTimerfd u.external :=
  old.of_files (run_files frames.instruction (saved_fp_view frames.fxsave) process step)

theorem PlatformFrames.schedule (frames : PlatformFrames) {s u tid es}
    (process : Pid1ProcessFacts s.external) (old : NoTimerfd s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : NoTimerfd u.external :=
  old.of_files (schedule_files process (saved_fp_view frames.fxsave) step)

end ProvableZdr.Gate.Proof.Timerfd
