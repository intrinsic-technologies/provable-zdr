import ProvableZdr.Gate.Contracts.Cleanup.RetryHistory
import ProvableZdr.Gate.Contracts.Cleanup.FirstTruncate

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- The initial fatal transition may clear pending input and append cleanup
actions before it consumes the open result. Both transitions preserve the
active attempt, its rows and the validity flag. -/
theorem truncate_monitor_projection {h e dest actions}
    (retry : (monAt installed h).session.phase ≠ .retryTruncate)
    (paused : (monAt installed h).session.phase ≠ .paused)
    (obs : RetryObservation .truncating e dest actions) (late : dest = .paused ∨ dest = .retryTruncate) :
    let a := monAt installed h
    let b := monAt installed (h ++ [e])
    b.session.phase = dest ∧ b.active = a.active ∧ b.attempts = a.attempts ∧ b.valid = a.valid := by
  let a := monAt installed h
  let start : Monitor := {a with session := {a.session with
    phase := .truncating
    pending := .empty
    actions := a.session.actions ++ #[.closeRequestFds,.truncateModel]}}
  have snoc : monAt installed (h ++ [e]) = {observe installed a e with pos := a.pos + 1} := by
    simp [a,monAt,monitor,List.foldl_append]
  dsimp only
  rw [snoc]
  cases obs with
  | quiet => rcases late with he | he <;> cases he
  | failed silent log call flags name neg err =>
    by_cases ph : a.session.phase = .truncating
    · rw [observe_truncate_retry ph silent (nsm_silent log) call flags name neg err]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rw [observe_first_truncate silent (nsm_silent log) call flags ph retry paused,
          observe_truncate_retry (a := start) rfl silent (nsm_silent log) call flags name neg err]
      exact ⟨rfl,rfl,rfl,rfl⟩
  | finished silent log call flags name done =>
    by_cases ph : a.session.phase = .truncating
    · rw [observe_truncate_finished ph silent (nsm_silent log) call flags name done]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rw [observe_first_truncate silent (nsm_silent log) call flags ph retry paused,
          observe_truncate_finished (a := start) rfl silent (nsm_silent log) call flags name done]
      exact ⟨rfl,rfl,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Cleanup
