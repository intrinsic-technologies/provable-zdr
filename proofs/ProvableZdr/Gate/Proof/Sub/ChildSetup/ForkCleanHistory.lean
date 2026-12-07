import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Contracts.Attempt.InputClose
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt Launch

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- An unsampled active attempt with no allocated pipes still has a clear preparation flag. -/
structure ActiveClear (a : Monitor) : Prop where
  holds : ∀ i q, a.active = some i → a.attempts[i]? = some q → q.pipes.size = 0 →
    q.t = none → q.setupFailed = false

private theorem ActiveClear.congr {a b} (old : ActiveClear a) (active : b.active = a.active)
    (attempts : b.attempts = a.attempts) : ActiveClear b := by
  constructor
  rw [active,attempts]
  exact old.holds

private theorem ActiveClear.noActive {a : Monitor} (h : a.active = none) : ActiveClear a := by
  constructor
  intro i q hit
  rw [h] at hit
  contradiction

private theorem ActiveClear.newRecord {b : Monitor} {old : Array Spec.Gate.Attempt} {k}
    (active : b.active = some old.size)
    (attempts : b.attempts = old.push {beginAt := k}) : ActiveClear b := by
  constructor
  intro i q hit row
  cases Option.some.inj (hit.symm.trans active)
  rw [attempts,Array.getElem?_push_size] at row
  cases Option.some.inj row
  exact fun _ _ => rfl

private theorem ActiveClear.feed {a} (old : ActiveClear a) (inp : Input) : ActiveClear (Feed a inp) := by
  rw [feed_def]
  simp only [Id.run,pure,modifyAttempt_def]
  repeat' split
  all_goals first
    | exact old.congr rfl rfl
    | exact ActiveClear.noActive rfl
    | (apply ActiveClear.newRecord _ rfl; apply congrArg some; exact Classical.byContradiction (fun bad => ‹¬ (_ != _) = true› (bne_iff_ne.mpr bad)))

private theorem ActiveClear.modify {a} (f : Spec.Gate.Attempt → Spec.Gate.Attempt)
    (kept : ∀ i q, a.active = some i → a.attempts[i]? = some q → (f q).pipes.size = 0 →
      (f q).t = none → (f q).setupFailed = false) : ActiveClear (ModifyAttempt a f) := by
  constructor
  intro i q active row
  rw [modifyAttempt_active] at active
  rw [modifyAttempt_get] at row
  simp only [active,ite_true] at row
  obtain ⟨prev,atPrev,rfl⟩ := Option.map_eq_some_iff.mp row
  exact kept i prev active atPrev

private theorem ActiveClear.accept {a} (old : ActiveClear a) (bs : ByteArray) : ActiveClear (acceptBytes a bs) := by
  unfold acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | exact old.congr rfl rfl | (apply ActiveClear.modify; exact old.holds)

private theorem ActiveClear.killFlag {a} (old : ActiveClear a) : ActiveClear {a with terminalKill := true} :=
  old.congr rfl rfl

private theorem ActiveClear.file {a} (old : ActiveClear a) (e c n) : ActiveClear (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first | exact old.congr rfl rfl | (apply ActiveClear.feed; exact old.congr rfl rfl)

private theorem ActiveClear.occupied {a : Monitor} {i q} (act : a.active = some i)
    (atQ : a.attempts[i]? = some q) {id} (first : q.pipes[0]? = some id) : ActiveClear (ModifyAttempt a
      (fun x => {x with setupFailed := true})) := by
  constructor
  intro j x active row empty
  rw [modifyAttempt_active] at active
  cases Option.some.inj (active.symm.trans act)
  rw [modifyAttempt_get] at row
  simp only [act,ite_true,atQ,Option.map_some,Option.some.injEq] at row
  subst x
  have present := (Array.getElem?_eq_some_iff.mp first).1
  exact (Nat.ne_of_gt present empty).elim

set_option maxHeartbeats 4000000 in
private theorem ActiveClear.request {a i q} (old : ActiveClear a) (act : a.active = some i)
    (rec : a.attempts[i]? = some q) (e c n) (notPipe : c.nr ≠ 293) : ActiveClear (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = ds
  simp only [Id.run]
  repeat' split
  all_goals first
    | contradiction
    | exact old.congr rfl rfl
    | exact old.feed _
    | (apply ActiveClear.modify; exact old.holds)
    | (apply ActiveClear.feed; apply ActiveClear.modify; exact old.holds)
    | (apply ActiveClear.feed; apply ActiveClear.killFlag; apply ActiveClear.modify; exact old.holds)
    | (apply ActiveClear.feed; apply ActiveClear.modify; intro _ _ _ _ _ no; cases no)
    | (apply ActiveClear.occupied act rec; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ‹_›).1)

set_option maxHeartbeats 4000000 in
theorem ActiveClear.observe {a} (old : ActiveClear a) (m : Model) (e : Edge)
    (off : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 293) : ActiveClear (observe m a e) := by
  unfold Spec.Gate.observe Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ old ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first | exact hb.congr rfl rfl | exact hb.accept _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' prior
        exact prior.feed (.nsm raw)
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb.congr rfl rfl
          | exact hb.feed _
          | (apply ActiveClear.feed; exact hb.congr rfl rfl)
          | (apply ActiveClear.feed; exact (hb.feed .fatal).congr rfl rfl)
          | exact hb.file _ _ _
          | (apply ActiveClear.request hb (by assumption) (by assumption); apply off _ (by assumption);
             simpa [bne_iff_ne] using ‹¬ (_ != pid1) = true›)
          | apply_assumption
    · intro J hj
      split
      · repeat inv_have_step
        exact hj _ _ (hb.congr rfl rfl)
      · exact hj _ _ hb

theorem ActiveClear.snoc {h e} (old : ActiveClear (monAt installed h))
    (off : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 293) :
    ActiveClear (monAt installed (h ++ [e])) :=
  (old.observe installed e off).congr (by simp [monAt,monitor]) (by simp [monAt,monitor])

end ProvableZdr.Gate.Proof.Sub.ChildSetup
