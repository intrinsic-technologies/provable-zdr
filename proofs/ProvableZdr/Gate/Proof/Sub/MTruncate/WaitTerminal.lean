import ProvableZdr.Gate.Proof.Sub.MTruncate.Terminal

/-! A failed PID-1 `wait4` ends the session's forks.

The monitor feeds every negative PID-1 `wait4` result to the session as `.waitError`, which
pauses it (terminal), so no later PID-1 fork is accepted. In the model such a result can follow
a real reap: the status copy fails after `wait4` has removed the child. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt Launch

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt

/-- A wait error always leaves the session in a terminal phase. -/
theorem isTerminalPhase_step_waitError (s : Session) :
    isTerminalPhase (step s .waitError).phase = true := by
  by_cases t : isTerminalPhase s.phase = true
  · exact isTerminalPhase_step .waitError t
  · have ha : isTerminalPhase (Advance s .waitError).phase = true := by
      rw [advance_def]
      cases hsp : s.phase <;> simp_all [isTerminalPhase, pause_def]
    have hr : Reading (Advance s .waitError).phase = false := by
      revert ha
      generalize (Advance s .waitError).phase = p
      cases p <;> simp [isTerminalPhase, reading_def]
    rw [step_eq_advance s .waitError hr]
    exact ha

private def TermOrInvalid (b : Monitor) : Prop :=
  b.valid = true → isTerminalPhase b.session.phase = true

private theorem requestStep_wait_failed {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (nr : c.nr = 61) (neg : n < 0) : isTerminalPhase (RequestStep a q e c n).session.phase = true := by
  rw [requestStep_def]
  dsimp only [Id.run]
  simp only [nr, neg, ite_true]
  change isTerminalPhase (Feed _ _).session.phase = true
  rw [Launch.feed_session]
  exact isTerminalPhase_step_waitError _

/-- The monitor's view of a completed PID-1 `wait4` with a negative result: unless it rejects the
edge, the session leaves it in a terminal phase. -/
theorem observe_wait_failed_terminal {m : Model} {a : Monitor} {e : Edge} {c : Call} {n : Int}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 61) (result : c.result = some n)
    (neg : n < 0) (valid : (observe m a e).valid = true) :
    isTerminalPhase (observe m a e).session.phase = true := by
  suffices main : TermOrInvalid (observe m a e) from main valid
  unfold Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine forIn_change (P := fun _ => True) (Q := TermOrInvalid) _ _ _ _ trivial
    (fun _ _ _ => trivial) ?_
  intro b _
  inv_have_step
  split
  change_jp1_step (fun _ : Monitor => True)
  · intro r b _
    refine forIn_change (P := fun _ => True) (Q := TermOrInvalid) _ _ _ _ trivial
      (fun _ _ _ => trivial) ?_
    intro b _
    simp (config := { decide := true }) only [call, pid, nr, result, bne_self_eq_false,
      Bool.false_eq_true, ite_false, Nat.reduceBEq, Bool.or_false, Bool.false_and, Bool.or_true,
      Bool.true_and, beq_self_eq_true]
    repeat' split
    all_goals intro hv
    all_goals first
      | (simp at hv; done)
      | exact requestStep_wait_failed nr neg
      | (simp_all; done)
  · intro J hJ
    split
    · repeat inv_have_step
      exact hJ _ _ trivial
    · exact hJ _ _ trivial

/-- After an observed failed PID-1 `wait4` at position `k`, no later PID-1 fork completes. -/
theorem no_fork_after_failed_wait {m : Model} {es : List Edge} (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {k : Nat} {e : Edge} {c : Call} {n : Int} (at_ : es[k]? = some e)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 61) (result : c.result = some n)
    (neg : n < 0)
    {j : Nat} {x : Edge} {c' : Call} {n' : Int} (later : k < j) (at' : es[j]? = some x)
    (call' : x.call = some c') (pid' : c'.tid = pid1) (nr' : c'.nr = 57) (result' : c'.result = some n') :
    False := by
  have valid : (observe m (monAt m (es.take k)) e).valid = true := by
    have := monAt_valid_take hv (k + 1)
    rw [monAt_take_succ m es at_] at this
    exact this
  have term : isTerminalPhase (monAt m (es.take (k + 1))).session.phase = true := by
    rw [monAt_take_succ m es at_]
    exact observe_wait_failed_terminal call pid nr result neg valid
  exact no_fork_after_terminal hv hsq term (by omega) at' call' pid' nr' result'

end ProvableZdr.Gate.Proof.Sub.MTruncate
