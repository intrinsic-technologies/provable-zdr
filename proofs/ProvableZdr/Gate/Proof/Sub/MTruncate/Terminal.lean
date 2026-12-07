import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt Launch

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- A fatal input always leaves the session in a terminal phase. -/
theorem isTerminalPhase_step_fatal (s : Session) : isTerminalPhase (step s .fatal).phase = true := by
  by_cases t : isTerminalPhase s.phase = true
  · exact isTerminalPhase_step .fatal t
  · have ha : isTerminalPhase (Advance s .fatal).phase = true := by
      rw [advance_def]
      cases hsp : s.phase <;> simp_all [isTerminalPhase, pause_def]
    have hr : Reading (Advance s .fatal).phase = false := by
      revert ha
      generalize (Advance s .fatal).phase = p
      cases p <;> simp [isTerminalPhase, reading_def]
    rw [step_eq_advance s .fatal hr]
    exact ha

private def TermOrInvalid (b : Monitor) : Prop :=
  b.valid = true → isTerminalPhase b.session.phase = true

/-- The monitor's view of a completed truncating open of PID 1: unless it rejects the edge,
the session leaves it in a terminal phase (`truncating`, `retryTruncate` or `paused`). -/
theorem observe_truncate_terminal {m : Model} {a : Monitor} {e : Edge} {c : Call} {n : Int}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 = 0x80201)
    (result : c.result = some n) (valid : (observe m a e).valid = true) :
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
    simp (config := { decide := true }) only [call, pid, nr, flags, result, bne_self_eq_false,
      Bool.false_eq_true, ite_false, Nat.reduceBEq, Bool.or_false, Bool.false_and,
      beq_self_eq_true, Bool.and_self, ite_true]
    split
    · intro bad; cases bad
    · intro _
      change isTerminalPhase (Feed _ _).session.phase = true
      rw [Launch.feed_session]
      apply isTerminalPhase_step
      dsimp only
      split
      · simp_all [isTerminalPhase]
      · rw [Launch.feed_session]; exact isTerminalPhase_step_fatal _
  · intro J hJ
    split
    · repeat inv_have_step
      exact hJ _ _ trivial
    · exact hJ _ _ trivial

theorem monAt_take_succ (m : Model) (es : List Edge) {k : Nat} {e : Edge}
    (hk : es[k]? = some e) :
    monAt m (es.take (k + 1)) =
      {(observe m (monAt m (es.take k)) e) with pos := (monAt m (es.take k)).pos + 1} := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hk
  have htake : es.take (k + 1) = es.take k ++ [e] := by
    rw [List.take_succ_eq_append_getElem hlt, heq]
  rw [htake]
  simp [monAt, monitor, List.foldl_append]

theorem monAt_valid_take {m : Model} {es : List Edge}
    (hv : (monAt m es).valid = true) (k : Nat) : (monAt m (es.take k)).valid = true :=
  monAt_valid_prefix m (es.take k) (es.drop k) (by simpa [List.take_append_drop] using hv)

/-- The single-edge monitor evolution at position `k` of a valid trace (as in
`AttemptStepHistory`, whose copy is private). -/
private theorem stepEvo_at (m : Model) (es : List Edge)
    (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {k : Nat} {e : Edge} (hk : es[k]? = some e) :
    StepEvo e (monAt m (es.take k)) (observe m (monAt m (es.take k)) e) := by
  have hlt : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
  have hsw := strictWindowInv_monAt m (es.take k) (fun j hj => by
    have hj' : j < k := by rw [List.length_take] at hj; omega
    have htake : (es.take k).take j = es.take j := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htake]; exact hsq j (by omega))
  have hv1 : (monAt m (es.take (k + 1))).valid = true := monAt_valid_take hv (k + 1)
  rw [monAt_take_succ m es hk] at hv1
  exact stepEvo_observe (minv_monAt m (es.take k)) hsw.win (hsq k hlt) hv1

/-- A terminal session phase persists along a valid trace. -/
theorem terminal_persists {m : Model} {es : List Edge} (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {k : Nat} (term : isTerminalPhase (monAt m (es.take k)).session.phase = true) :
    ∀ j, k ≤ j → isTerminalPhase (monAt m (es.take j)).session.phase = true := by
  intro j hle
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; exact term
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have prev := ih hkn
      cases hget : es[n]? with
      | none =>
        have : es.length ≤ n := List.getElem?_eq_none_iff.mp hget
        rw [List.take_of_length_le (by omega)]
        rw [List.take_of_length_le (by omega)] at prev
        exact prev
      | some e =>
        rw [monAt_take_succ m es hget]
        exact (stepEvo_at m es hv hsq hget).term_mono prev
    · have : k = n + 1 := by omega
      subst this; exact term

/-- No PID-1 fork completes at or after a terminal prefix of a valid trace. -/
theorem no_fork_after_terminal {m : Model} {es : List Edge} (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {k : Nat} (term : isTerminalPhase (monAt m (es.take k)).session.phase = true)
    {j : Nat} {x : Edge} {c : Call} {n : Int} (later : k ≤ j) (at_ : es[j]? = some x)
    (call : x.call = some c) (pid : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some n) :
    False :=
  (stepEvo_at m es hv hsq at_).term_no_fork (terminal_persists hv hsq term j later) c n call pid nr result

/-- After an observed truncating open of PID 1 at position `k`, no later PID-1 fork completes. -/
theorem no_fork_after_truncate {m : Model} {es : List Edge} (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {k : Nat} {e : Edge} {c : Call} {n : Int} (at_ : es[k]? = some e)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 = 0x80201)
    (result : c.result = some n)
    {j : Nat} {x : Edge} {c' : Call} {n' : Int} (later : k < j) (at' : es[j]? = some x)
    (call' : x.call = some c') (pid' : c'.tid = pid1) (nr' : c'.nr = 57) (result' : c'.result = some n') :
    False := by
  have valid : (observe m (monAt m (es.take k)) e).valid = true := by
    have := monAt_valid_take hv (k + 1)
    rw [monAt_take_succ m es at_] at this
    exact this
  have term : isTerminalPhase (monAt m (es.take (k + 1))).session.phase = true := by
    rw [monAt_take_succ m es at_]
    exact observe_truncate_terminal call pid nr flags result valid
  exact no_fork_after_terminal hv hsq term (by omega) at' call' pid' nr' result'

end ProvableZdr.Gate.Proof.Sub.MTruncate
