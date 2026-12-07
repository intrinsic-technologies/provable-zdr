import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # The launch premises at a state with source facts

`Launch/Interface.lean` states its premises at every reached state (`Invariant installed h s w →
…`). A step of the history induction has the source facts of its own history only, and no
`Invariant.sourceFacts`; the forms here ask each premise at a state with source facts
(`SourceFacts h s`). Each main-proof form gives its `…At` form (`….at`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

/-- `LaunchStarting` at a state with source facts. -/
def LaunchStartingAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400eb5 → PreClock h

/-- `PrepareSite` at a state with source facts. -/
def PrepareSiteAt : Prop :=
  ∀ {h s w task entry nr}, Invariant installed h s w → SourceFacts h s →
    SavedCall h s task entry nr → Prepare h s → PreClock h ∧ nr ∈ [1, 3, 293]

/-- `SleepSite` (`Launch/Interface.lean`) at a state with source facts. -/
def SleepSiteAt : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 230 →
    ∃ keys j k r i q t killAt replyAt, Active h i q ∧
      (monAt installed h).session.phase = .waitingToKill keys j k r ∧ q.t = some t ∧
      requestDeadlines t (monAt installed h).session.lifetimeMs = some (killAt, replyAt) ∧
      (Engine.syscallArguments entry.context).arg1 = 1 ∧
      (Engine.syscallArguments entry.context).arg2 = 1 ∧
      timespec s (Engine.syscallArguments entry.context).arg3 = some killAt

theorem SleepSite.at (site : SleepSite) : SleepSiteAt := fun inv _ call => site inv call

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
