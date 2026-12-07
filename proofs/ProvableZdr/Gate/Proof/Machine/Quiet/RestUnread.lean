import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMonitor
import ProvableZdr.Gate.Contracts.Attempt.History

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude ProvableZdr.Gate.Contracts.Attempt

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- Properties of the beginning and output of every attempt that has no wait status.
A new attempt starts at the monitor position with an empty output and an open reader. -/
private structure Unwaited (P : Nat → Nat → Bool → ByteArray → Prop) (a : Monitor) : Prop where
  fresh : ∀ i, P i a.pos false .empty
  rows : ∀ i q, a.attempts[i]? = some q → q.waited = none → P i q.beginAt q.drained q.output

private theorem Unwaited.same {P a b} (h : Unwaited P a) (rows : b.attempts = a.attempts)
    (pos : b.pos = a.pos) : Unwaited P b :=
  ⟨pos ▸ h.fresh, fun i q got => h.rows i q (rows ▸ got)⟩

private theorem Unwaited.modify {P a} (h : Unwaited P a) (f : Attempt → Attempt)
    (keep : ∀ i q, a.active = some i → a.attempts[i]? = some q →
      (f q).waited = none → P i (f q).beginAt (f q).drained (f q).output) :
    Unwaited P (ModifyAttempt a f) := by
  refine ⟨(modifyAttempt_pos a f) ▸ h.fresh, ?_⟩
  intro i q row w
  rw [modifyAttempt_get] at row
  split at row
  · rename_i active
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp row
    exact keep i old active was w
  · exact h.rows i q row w

private theorem Unwaited.push {P a b} (h : Unwaited P a)
    (rows : b.attempts = a.attempts.push {beginAt := a.pos}) (pos : b.pos = a.pos) :
    Unwaited P b := by
  refine ⟨pos ▸ h.fresh, ?_⟩
  intro i q row w
  rw [rows, Array.getElem?_push] at row
  split at row
  · cases row; exact h.fresh i
  · exact h.rows i q row w

private theorem Unwaited.feed {P a} (h : Unwaited P a) (input : Input) :
    Unwaited P (Feed a input) := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.same rfl rfl
    | exact h.push rfl rfl
    | exact h.push rfl (modifyAttempt_pos _ _)
    | (constructor
       · intro i
         change P i (ModifyAttempt _ _).pos false ByteArray.empty
         rw [modifyAttempt_pos]
         exact h.fresh i
       · intro j q row w
         change (ModifyAttempt _ (fun x => {x with finishAt := some a.pos})).attempts[j]? = some q at row
         rw [modifyAttempt_get] at row
         split at row
         · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp row
           exact h.rows j old was w
         · exact h.rows j q row w)

private theorem Unwaited.accept {P a} (h : Unwaited P a) (bs : ByteArray) :
    Unwaited P (acceptBytes a bs) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.same rfl rfl
    | (apply Unwaited.modify
       · exact h.same rfl rfl
       · exact fun i q _ row w => h.rows i q row w)

private theorem Unwaited.file {P a} (h : Unwaited P a) (e : Edge) (c : Call) (n : Int) :
    Unwaited P (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first | exact h.same rfl rfl | (apply Unwaited.feed; exact h.same rfl rfl)

private theorem Unwaited.request {P a} {i : Nat} {q : Attempt} (h : Unwaited P a)
    (act : a.active = some i) (get : a.attempts[i]? = some q) (e : Edge) (c : Call) (n : Int) :
    Unwaited P (RequestStep a q e c n) := by
  have changed (f : Attempt → Attempt) (keep : (f q).waited = none →
      P i (f q).beginAt (f q).drained (f q).output) : Unwaited P (ModifyAttempt a f) := by
    apply h.modify
    intro j old on row
    cases Option.some.inj (act.symm.trans on)
    cases Option.some.inj (get.symm.trans row)
    exact keep
  rw [requestStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h.same rfl rfl
    | exact h.feed _
    | (apply Unwaited.feed)
    | skip
  all_goals first
    | exact h.same rfl rfl
    | (apply changed)
    | (refine Unwaited.same (a := ModifyAttempt a _) (changed _ ?_) rfl rfl)
  all_goals first | exact h.rows i q get | (intro w; contradiction) | simp_all

set_option maxHeartbeats 4000000 in
private theorem Unwaited.observe {P a} (h : Unwaited P a) (m : Model) (e : Edge) :
    Unwaited P (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first | exact hb | exact hb.same rfl rfl | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb
          | exact hb.same rfl rfl
          | exact hb.feed _
          | (apply Unwaited.feed; exact hb.same rfl rfl)
          | (apply Unwaited.feed; exact (hb.feed .fatal).same rfl rfl)
          | exact hb.file _ _ _
          | (apply Unwaited.request hb <;> assumption)
          | apply_assumption
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.same rfl rfl)
      · exact hJ _ _ hb

/-- Before the wait, an observed row is either freshly created or keeps its old start,
drain flag and output. -/
theorem unwaited_back {h : List Edge} {e : Edge} {i : Nat} {q : Attempt}
    (row : (monAt installed (h ++ [e])).attempts[i]? = some q) (w : q.waited = none) :
    (q.beginAt = h.length ∧ q.drained = false ∧ q.output = .empty) ∨
      ∃ old, (monAt installed h).attempts[i]? = some old ∧ old.waited = none ∧
        old.beginAt = q.beginAt ∧ old.drained = q.drained ∧ old.output = q.output := by
  let old := monAt installed h
  let P := fun (i k : Nat) (d : Bool) (o : ByteArray) =>
    (k = h.length ∧ d = false ∧ o = .empty) ∨
      ∃ q, old.attempts[i]? = some q ∧ q.waited = none ∧ q.beginAt = k ∧ q.drained = d ∧ q.output = o
  have before : Unwaited P old :=
    ⟨fun _ => Or.inl ⟨(recAt_monitor installed (history h)).2, rfl, rfl⟩,
     fun i q r nw => Or.inr ⟨q, r, nw, rfl, rfl, rfl⟩⟩
  rw [Sub.KfFields.SinkMonitor.monAt_append] at row
  exact (before.observe installed e).rows i q row w

end ProvableZdr.Gate.Proof.QuietRest
