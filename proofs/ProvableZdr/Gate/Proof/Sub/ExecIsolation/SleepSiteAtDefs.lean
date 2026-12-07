import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.InterfaceAt
import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! # The premises of `sleepSite_of` at a state with source facts

The premises `NotOtherSleep`, `SleepPhase` and `SleepTimespec` of `sleepSite_of`
(`ExecIsolation/SleepSite.lean`), stated at every reached state, and their forms at a state with
source facts, for `sleepSite_at` (`ExecIsolation/SleepSiteSrc.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteProof
open Spec Spec.Gate LinuxUser CallSetup
open Sub.Kept Sub.Pid1OpenSites.Launch

/-! ## Premises -/

/-- Outside the prepare code, PID 1's saved sleep is not under the CALLs 0x400951 and 0x400f56
(`PostForkNumbers.lean`, from the backward closure `Sub.ChildAssembly.PostFork.postForkRow`, whose
live set holds the sleep wrapper under those CALLs). -/
def NotOtherSleep : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 230 → ¬ Prepare h s →
    ¬ [0x400951] <+: callSites h ∧ ¬ [0x400f56] <+: callSites h

/-- Premise (monitor walk from the fork reply through the parent closes and interrupted sleeps):
at PID 1's saved launch sleep the session waits to kill, and its deadlines are the active
attempt's (`forking` takes them from `requestDeadlines` at the clock sample, and `forkResult true`
keeps them). -/
def SleepPhase : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 230 →
    ∃ keys j k r i q t, Active h i q ∧ (monAt installed h).session.phase = .waitingToKill keys j k r ∧
      q.t = some t ∧ requestDeadlines t (monAt installed h).session.lifetimeMs = some (k, r)

/-- Premise (deadline arithmetic): at PID 1's saved launch
sleep, the timespec at `[rsp+0x160]` = 0x447b30 holds the kill deadline: 0x403725 to 0x403794
compute `t + r15 * 10^6` from the clock words and split it with the magic division, `r15` being
the configured kill offset (loaded at 0x4036b3; it must be `lifetimeMs - 300`, not checked here),
and no store or call from 0x40379c to the sleep writes those 16 bytes. -/
def SleepTimespec : Prop :=
  ∀ {h s w task entry i q t killAt replyAt}, Invariant installed h s w →
    SavedCall h s task entry 230 → [0x403849] <+: callSites h → Active h i q → q.t = some t →
    requestDeadlines t (monAt installed h).session.lifetimeMs = some (killAt, replyAt) →
    timespec s 0x447b30 = some killAt

/-! ## At a state with source facts -/

/-- `NotOtherSleep` at a state with source facts. -/
def NotOtherSleepAt : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 230 →
    ¬ Prepare h s → ¬ [0x400951] <+: callSites h ∧ ¬ [0x400f56] <+: callSites h

/-- `SleepPhase` at a state with source facts. -/
def SleepPhaseAt : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 230 →
    ∃ keys j k r i q t, Active h i q ∧ (monAt installed h).session.phase = .waitingToKill keys j k r ∧
      q.t = some t ∧ requestDeadlines t (monAt installed h).session.lifetimeMs = some (k, r)

/-- `SleepTimespec` at a state with source facts. -/
def SleepTimespecAt : Prop :=
  ∀ {h s w task entry i q t killAt replyAt}, Invariant installed h s w → SourceFacts h s →
    SavedCall h s task entry 230 → [0x403849] <+: callSites h → Active h i q → q.t = some t →
    requestDeadlines t (monAt installed h).session.lifetimeMs = some (killAt, replyAt) →
    timespec s 0x447b30 = some killAt

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteProof
