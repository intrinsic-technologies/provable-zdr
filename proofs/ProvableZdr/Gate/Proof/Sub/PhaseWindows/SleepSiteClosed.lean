import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WindowWired
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSite
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherSleep
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespec
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SampleInBuffer

/-! # `SleepSite` with every `ChildExec*` part supplied

`NotOtherSleep` is `notOtherSleep`, `SleepPhase` is `sleepPhase`,
and `SleepTimespec` is `sleepTimespec_of_outputSpill`. Remaining hypotheses:
`LaunchStarting` (`launchStarting_of`) and `SlotCalls.OutputSpill`.
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Sub.Pid1OpenSites.Launch

theorem sleepSite_closed (starting : LaunchStarting) (spill : Sub.Kept.SlotCalls.OutputSpill) :
    SleepSite :=
  Sub.ExecIsolation.sleepSite_of starting Sub.ChildAssembly.notOtherSleep
    (sleepPhase starting Sub.ChildAssembly.notOtherSleep)
    (Sub.ExecIsolation.sleepTimespec_of_outputSpill spill)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
