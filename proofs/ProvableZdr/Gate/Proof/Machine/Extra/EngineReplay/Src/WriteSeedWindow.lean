import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecChannels
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser Extra.ChildTrack
open Sub.Pid1OpenSites.Launch (Active)

/- The monitor argument of ExecIsolation.window_attempt, at source level. -/
/-- An outstanding child is the child of the monitor's active attempt, not yet collected. -/
private theorem active_of_outstanding {h : List Edge} {tid : Tid} (valid : (monAt installed h).valid = true)
    (current : outstandingChild h = some tid) :
    ∃ i q, Active h i q ∧ q.child = some tid ∧ q.waited = none := by
  rw [Launch.outstandingChild_eq_active installed h valid] at current
  unfold Launch.activeChild at current
  cases act : (monAt installed h).active with
  | none => simp [act] at current
  | some i =>
    cases att : (monAt installed h).attempts[i]? with
    | none => simp [act, att] at current
    | some q =>
      simp only [act, att, Option.bind_some] at current
      by_cases done : q.waited.isSome = true
      · simp [done] at current
      · simp only [done, Bool.false_eq_true, ite_false] at current
        exact ⟨i, q, ⟨act, att⟩, current, Option.not_isSome_iff_eq_none.mp done⟩

/-- Along the setup window of an outstanding child, the monitor's active attempt is the fork's,
with the fork's child and output pipe. -/
private theorem window_attempt_len {pre : List Edge} {fork : Edge} {tid : Tid} {p : AttemptChannels}
    (birth : Birth pre fork tid p) :
    ∀ (n : Nat) (past : List Edge), past.length = n → ∀ {s : KernelState} {w : Cursor},
      Invariant installed ((pre ++ [fork]) ++ past) s w →
      (∀ i ≤ past.length, outstandingChild ((pre ++ [fork]) ++ past.take i) = some tid) →
      ∃ q, Active ((pre ++ [fork]) ++ past) p.attempt q ∧ q.child = some tid ∧
        q.pipes[1]? = some p.output := by
  intro n
  induction n with
  | zero =>
    intro past len s w _ _
    have empty : past = [] := List.eq_nil_of_length_eq_zero len
    subst empty
    obtain ⟨q, active, record, child, _, output, _⟩ := birth.2.2.2.2.1
    exact ⟨q, ⟨by simpa using active, by simpa using record⟩, child, output⟩
  | succ n ihn =>
    intro whole_past len s w inv current
    have ne : whole_past ≠ [] := by
      intro empty
      rw [empty] at len
      cases len
    obtain ⟨past, x, rfl⟩ : ∃ past x, whole_past = past ++ [x] :=
      ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    have lenPast : past.length = n := by simp at len; omega
    let h0 := (pre ++ [fork]) ++ past
    have whole : (pre ++ [fork]) ++ (past ++ [x]) = h0 ++ [x] := by simp [h0]
    rw [whole] at inv ⊢
    obtain ⟨v, invBefore⟩ : ∃ v, Invariant installed h0 x.before v := by
      obtain ⟨v, cut⟩ := inv.prefix h0.length x (by simp)
      rw [List.take_left] at cut
      exact ⟨v, cut⟩
    have prior : ∀ i ≤ past.length, outstandingChild ((pre ++ [fork]) ++ past.take i) = some tid :=
      fun i bound => by
        have at_ := current i (by simp; omega)
        rw [List.take_append_of_le_length (by omega)] at at_
        exact at_
    obtain ⟨q, ⟨active, record⟩, child, output⟩ := ihn past lenPast invBefore prior
    -- one monitor step
    have hk : (h0 ++ [x])[h0.length]? = some x := by simp
    have evo := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.stepEvo_at) installed (h0 ++ [x]) inv.endpoint.monitor
      (fun k bound => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt bound)) hk
    have succ := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.monAt_take_succ) installed (h0 ++ [x]) hk
    rw [List.take_left] at evo succ
    have full : (h0 ++ [x]).take (h0.length + 1) = h0 ++ [x] :=
      List.take_of_length_le (by simp)
    rw [full] at succ
    obtain ⟨q', record', _, _, keep, _, _, _, _, _, pipes⟩ := evo.active_evo p.attempt q active record
    have child' : q'.child = some tid := (keep (by simp [child])).trans child
    have pipes' : q'.pipes = q.pipes := by
      rcases pipes with same | ⟨none, _⟩
      · exact same
      · rw [child] at none
        cases none
    -- the active attempt after the step
    have outstanding := current (past.length + 1) (by simp)
    rw [List.take_of_length_le (by simp), whole] at outstanding
    obtain ⟨j, qj, ⟨activeJ, recordJ⟩, childJ, _⟩ := active_of_outstanding inv.endpoint.monitor outstanding
    rw [succ] at activeJ recordJ
    have same : j = p.attempt := by
      rcases evo.active_new j activeJ with was | fresh
      · exact Option.some.inj (was.symm.trans active)
      · have pushedJ := (evo.pushed j qj fresh recordJ).2.1
        rw [childJ] at pushedJ
        cases pushedJ
    subst same
    refine ⟨q', ⟨?_, ?_⟩, child', ?_⟩
    · rw [succ]
      exact activeJ
    · rw [succ]
      exact record'
    · rw [pipes']
      exact output

theorem trackedOutputWindow {pre : List Edge} {fork : Edge} {tid : Tid} {p : AttemptChannels}
    (birth : Birth pre fork tid p) (past : List Edge) {s : KernelState} {w : Cursor}
    (inv : Invariant installed ((pre ++ [fork]) ++ past) s w)
    (current : ∀ i ≤ past.length, outstandingChild ((pre ++ [fork]) ++ past.take i) = some tid) :
    ∃ q, Active ((pre ++ [fork]) ++ past) p.attempt q ∧ q.child = some tid ∧
      q.pipes[1]? = some p.output :=
  window_attempt_len birth past.length past rfl inv current

/-! ## The census -/


end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
