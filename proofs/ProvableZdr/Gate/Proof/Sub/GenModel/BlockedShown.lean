import ProvableZdr.Gate.Proof.Machine.Extra.Wait4History
import ProvableZdr.Gate.Proof.ScrubProgress

/-! # While PID 1 is blocked, only its own resume shows its context (`BlockedShownByResume`)

`Control.scrubContext u` is defined only when PID 1 is the current task in user mode or is parked.
While PID 1 is blocked, every accepted decision other than `.resume pid1` keeps PID 1's phase
(`Extra.KernelStop.wait4_blocked_kept_of_handlers`, which holds for any blocked wait, not only
`wait4`): the successor's phase still carries the blocked entry (a pending call, a blocked wait or
an interrupted call), so no context is shown. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

namespace Sub.GenModel

/-- A phase that carries a saved syscall entry shows no context. -/
theorem scrubContext_none_of_carries {u : KernelState} {t : Task} {entry : SyscallEntry}
    (found : u.external.task? pid1 = some t) (carries : Coverage.Carries t.phase entry) :
    Control.scrubContext u = none := by
  rcases carries with phase | ⟨wait, phase⟩ | ⟨code, phase⟩ <;>
    simp [Control.scrubContext, found, phase, bind, Option.bind]

/-- `BlockedShownByResume` from the source facts of the history induction: while PID 1 is
blocked, an accepted step other than a resume of PID 1 shows no context. -/
theorem blockedShownByResume_of_src {h s d u es} {task : Task} {entry : SyscallEntry}
    {wait : Wait} {w : Cursor} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (step : Engine.step P s d = .next u es) (shown : Control.scrubContext u ≠ none) :
    ∃ answers, d = .resume pid1 answers := by
  refine Classical.byContradiction fun other => ?_
  have other' : ∀ a, d ≠ .resume pid1 a := fun a eq => other ⟨a, eq⟩
  obtain ⟨next, now, carries⟩ := Extra.KernelStop.wait4_blocked_kept_of_handlers
    Extra.KernelStop.Wait4Handler.native_handlers inv src step found blocked other'
  exact shown (scrubContext_none_of_carries now carries)

/-- **`BlockedShownByResume`**: while PID 1 is blocked, the only accepted step that yields a scrub
context is a resume of PID 1. -/
theorem blockedShownByResume :
    ∀ {h s w d u es} {task : Task} {entry : SyscallEntry} {wait : Wait}, Invariant installed h s w →
      s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      Engine.step P s d = .next u es → Control.scrubContext u ≠ none →
      ∃ answers, d = .resume pid1 answers :=
  fun inv found blocked step shown =>
    blockedShownByResume_of_src inv inv.sourceFacts found blocked step shown

end Sub.GenModel
end ProvableZdr.Gate.Proof
