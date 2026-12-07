import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.InterfaceAt

/-! # `SleepReturn`: the completion behind the deadline sleep's continuation

At the continuation `0x40384e` of the deadline sleep CALL (0x403849), `rax` is the result the
monitor recorded for PID 1's saved `clock_nanosleep` call, and no PID-1 call has been recorded
since. The backward walk proving it (RET 0x40034b, last arrival at the SYSCALL continuation) is
the parent's half of `SleepWoken` (`Kill/SleepReturn.lean`); `Kill/Woken.lean` takes it as a
hypothesis. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- At the deadline sleep's continuation, `rax` is the recorded result of PID 1's saved call
numbered 230, and every later edge records no PID-1 call. -/
def SleepReturn : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x40384e →
  ∃ pre e tail v task entry, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
    SavedCall pre e.before task entry 230 ∧
    e.call = some ⟨pid1, 230, Engine.syscallArguments entry.context, some (s.regValue .rax).toInt⟩ ∧
    ∀ x ∈ tail, ∀ c, x.call = some c → c.tid ≠ pid1

/-- At the deadline sleep's continuation the site is the launch: the last site marker PID 1
passed is the fork CALL 0x4037a5 (`Kill/CollectSite.lean`). -/
def CollectSite : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x40384e → siteAt h s = .launch

/-! ## At a state with source facts

The same premises asked only at a state with source facts (`SourceFacts h s`), so that a step of
the history induction, which has the source facts of its own history and no `Invariant.sourceFacts`,
can supply and consume them. -/

/-- `SleepReturn` at a state with source facts. -/
def SleepReturnAt : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
  Control.selected s → s.RIP = 0x40384e →
  ∃ pre e tail v task entry, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
    SavedCall pre e.before task entry 230 ∧
    e.call = some ⟨pid1, 230, Engine.syscallArguments entry.context, some (s.regValue .rax).toInt⟩ ∧
    ∀ x ∈ tail, ∀ c, x.call = some c → c.tid ≠ pid1

/-- `CollectSite` at a state with source facts. -/
def CollectSiteAt : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
  Control.selected s → s.RIP = 0x40384e → siteAt h s = .launch

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
