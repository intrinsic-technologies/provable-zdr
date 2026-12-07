import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReadsSink
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

/-!
# PID 1's descriptor calls during setup (`Pid1SetupCloses`)

`pid1SetupCloses_of` reduces the census of `ReadsSink.lean` to inputs that
the `pid1SetupCalls_of` already takes, plus one site statement of the same family as
`ParentCloseSite`:

* the descriptor call is a `close`: `Pid1SetupSite` puts PID 1's saved call at the launch site past
  the prepare code, and there `PostForkNumbers` admits none of `open`, `socket`, `pipe2`;
* the closed descriptor holds no readable description of the output pipe: premise
  `ParentCloseKeepsSink`, at the monitor's active attempt; `window_attempt` identifies that
  attempt during setup with the fork's (`p.attempt`, its pipes, its child).

`Pid1SetupSite` speaks of a child with a resume context, so the reduced census is
`Pid1SetupClosesLive` (`Pid1SetupCloses` with that context before the edge). `Pipes.Pid1ReadsSink`
carries the same context before each edge of the tail (from `Pipes.SetupResumes` at both uses), so
`pid1ReadsSink_of_sites` closes it.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack Sub.ChildExec.Pipes Sub.Pid1OpenSites ForkHistory
open Sub.Pid1OpenSites.Launch (SavedCall Active Prepare PostForkNumbers savedFile)
open SetupFrames (Pid1SetupSite)

/-! ## The open fact -/

/-! ## The active attempt during setup is the fork's -/

/-- An outstanding child is the child of the monitor's active attempt, not yet collected. -/
theorem active_of_outstanding {h : List Edge} {tid : Tid} (valid : (monAt installed h).valid = true)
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

/-- The active attempt keeps its entire pipe array while this child remains outstanding. -/
theorem window_attempt_pipes_len {pre : List Edge} {fork : Edge} {tid : Tid} {p : AttemptChannels}
    (birth : Birth pre fork tid p) (Q : Array PipeId → Prop)
    (initial : ∀ q, Active (pre ++ [fork]) p.attempt q → Q q.pipes) :
    ∀ (n : Nat) (past : List Edge), past.length = n → ∀ {s : KernelState} {w : Cursor},
      Invariant installed ((pre ++ [fork]) ++ past) s w →
      (∀ i ≤ past.length, outstandingChild ((pre ++ [fork]) ++ past.take i) = some tid) →
      ∃ q, Active ((pre ++ [fork]) ++ past) p.attempt q ∧ q.child = some tid ∧
        Q q.pipes := by
  intro n
  induction n with
  | zero =>
    intro past len s w _ _
    have empty : past = [] := List.eq_nil_of_length_eq_zero len
    subst empty
    obtain ⟨q, active, record, child, _⟩ := birth.2.2.2.2.1
    exact ⟨q, ⟨by simpa using active, by simpa using record⟩, child, initial q ⟨active,record⟩⟩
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
    obtain ⟨q, ⟨active, record⟩, child, pipesAt⟩ := ihn past lenPast invBefore prior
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
      exact pipesAt

/-! ## The census -/

/-! ## The leaf it feeds -/

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
