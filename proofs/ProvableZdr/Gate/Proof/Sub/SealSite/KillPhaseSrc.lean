import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Sleep
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteSrc
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WindowWiredSrc
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherSleepSrc
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalkCore
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SampleInBuffer
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc.Close

/-! # `killPhase_holds` at states with source facts (plaintextAt supplier)

`killPhaseAt_holds : Launch.KillPhaseAt`: at PID 1's kill site 0x403860, at a reached state with
source facts, the session is collecting. It is `killPhase_holds` (`DeadlineLaunchSource.lean`)
with every premise asked at states with source facts, so nothing here imports the history
induction:
* `Kill.killPhaseAt_ofSite` leaves `Launch.SleepSiteAt`;
* `ExecIsolation.sleepSite_at` leaves its four premises:
  - `PrepareSiteAt`: `prepareSite_at` (`PrepareWalkCore.lean`) from `LaunchStartingAt`, which is
    `Launch.StartSrc.launchStartingAt_holds` (`Launch/StartSrc/Close.lean`, the REQ/END
    walk mirrored onto `InvSrc`);
  - `NotOtherSleepAt`: `ChildAssembly.notOtherSleep_at`;
  - `SleepPhaseAt`: `PhaseWindows.sleepPhase_src` from the two above;
  - `SleepTimespecAt`: `ExecIsolation.sleepTimespecAt_of_outputSpill` (`KillSrc/SampleInBuffer.lean`)
    from the main proof's `Pid1Prov.outputSpill`.

All premises are discharged.

`SleepTimespecAt` is the main proof's `SleepTimespec` proof moved to source facts (`ExecIsolation/KillSrc/`):
its bytes row `sleepBytes` and the CONFIG row `killWordRow` run on the engine copy
`KillSrc/EngineZ.lean`, whose call obligations receive the source facts. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept Pid1OpenSites
open Pid1OpenSites.Launch ExecIsolation.SleepSiteProof

/-- `LaunchStarting` at states with source facts (`Launch/StartSrc/Close.lean`). -/
theorem launchStartingAt_holds : LaunchStartingAt :=
  StartSrc.launchStartingAt_holds

/-- `SleepTimespec` at states with source facts, from the main proof's output spill. -/
theorem sleepTimespecAt_holds : SleepTimespecAt :=
  ExecIsolation.sleepTimespecAt_of_outputSpill Pid1Prov.outputSpill

/-- `PrepareSiteAt`, from `LaunchStartingAt`. -/
theorem prepareSiteAt_holds : PrepareSiteAt :=
  prepareSite_at launchStartingAt_holds

/-- `Launch.SleepSiteAt`, from the four premises of `ExecIsolation.sleepSite_at`. -/
theorem sleepSiteAt_holds : SleepSiteAt :=
  ExecIsolation.sleepSite_at prepareSiteAt_holds ChildAssembly.notOtherSleep_at
    (PhaseWindows.sleepPhase_src prepareSiteAt_holds ChildAssembly.notOtherSleep_at) sleepTimespecAt_holds

/-- **`killPhase_holds` at states with source facts.** -/
theorem killPhaseAt_holds : Launch.KillPhaseAt :=
  Kill.killPhaseAt_ofSite sleepSiteAt_holds

end ProvableZdr.Gate.Proof.Sub.SealSite
