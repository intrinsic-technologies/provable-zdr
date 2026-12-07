import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.CollectSite
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepReturn
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Woken
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepKept

/-! # The sleep chain to `KillPhase`

`SleepReturn` (`Kill/SleepReturn.lean`) with its site premise closed by `CollectSite`
(`Kill/CollectSite.lean`), and `KillPhase` from it (`Kill/Woken.lean`).
`Launch.Pid1SleepKept` is closed by `pid1SleepKept_of` (`Kill/SleepKept.lean`), so the only open
premise of `killPhase_ofSite` is `Launch.SleepSite`.

The same chain at states with source facts (`…At`, `Kill/SleepDefs.lean`) needs no source facts
at other states: `killPhaseAt_ofSite` leaves `Launch.SleepSiteAt` as the only premise. Nothing here
imports the history induction. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup
open NoChild

/-- `SleepReturnAt` with its kernel premise and site closed. -/
theorem sleepReturn_atKept : Launch.SleepReturnAt :=
  sleepReturn_at pid1SleepKept_at collectSite_at

/-- **KillPhaseAt** from `SleepSiteAt` alone. -/
theorem killPhaseAt_ofSite (site : Launch.SleepSiteAt) : Launch.KillPhaseAt :=
  killPhase_at_of_sleep sleepReturn_atKept site

/-- `SleepReturn` with the site at the sleep continuation from `CollectSite`. -/
theorem sleepReturn_ofKept (facts : Facts) (kept : Launch.Pid1SleepKept) : Launch.SleepReturn :=
  sleepReturn_of facts kept (fun inv sel pc => collectSite_of facts inv sel pc)

/-- **KillPhase** from the kernel frame of the sleep entry and `SleepSite`. -/
theorem killPhase_ofKept (facts : Facts) (kept : Launch.Pid1SleepKept)
    (site : Launch.SleepSite) : Launch.KillPhase :=
  killPhase_of_sleep facts (sleepReturn_ofKept facts kept) site

/-- **KillPhase** from `SleepSite` alone. -/
theorem killPhase_ofSite (facts : Facts) (site : Launch.SleepSite) : Launch.KillPhase :=
  killPhase_ofKept facts (pid1SleepKept_of facts) site

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
