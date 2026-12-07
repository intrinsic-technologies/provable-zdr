import ProvableZdr.Gate.Contracts.Reply.MonitorAct

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser Contracts.Attempt

set_option quotPrecheck false
set_option maxHeartbeats 3000000
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private def Clear (a : Monitor) := ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → q.waitFailed = false

private theorem Clear.modifies {a b x : Monitor} {f : Attempt → Attempt} (ha : Clear a)
    (att : x.attempts = (ModifyAttempt b f).attempts) (same : b.attempts = a.attempts)
    (hf : ∀ q, (f q).waitFailed = q.waitFailed) : Clear x := by
  intro j y found
  rw [att, modifyAttempt_get, same] at found
  split at found
  · cases old : a.attempts[j]? with
    | none => rw [old] at found; cases found
    | some q => rw [old] at found; cases found; exact (hf _).trans (ha j _ old)
  · exact ha j y found

private theorem Clear.updated {a : Monitor} (h : Clear a) (f : Attempt → Attempt)
    (hf : ∀ q, (f q).waitFailed = q.waitFailed) : Clear (ModifyAttempt a f) :=
  h.modifies rfl rfl hf

private theorem Clear.pushes {a b : Monitor} {p : Nat} (ha : Clear a)
    (att : b.attempts = a.attempts.push {beginAt := p}) : Clear b := by
  intro j q found
  rw [att, Array.getElem?_push] at found
  split at found
  · cases found; rfl
  · exact ha j q found

private theorem Clear.feed {a : Monitor} (h : Clear a) (input : Input) : Clear (Feed a input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals try simp only [pure]
  all_goals first
    | exact h
    | exact h.pushes rfl
    | exact h.modifies rfl rfl (fun _ => rfl)

private theorem Clear.accept {a : Monitor} (h : Clear a) (bs : ByteArray) : Clear (acceptBytes a bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals try simp only [pure]
  all_goals first | exact h | exact h.modifies rfl rfl (fun _ => rfl)

private theorem Clear.request {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : Clear a) (q : Attempt)
    (wait : c.nr = 61 → 0 ≤ n) : Clear (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals try simp only [pure]
  all_goals first
    | exact h
    | exact h.modifies rfl rfl (fun _ => rfl)
    | (apply Clear.feed; first | exact h | exact h.updated _ (fun _ => rfl) | exact h.modifies rfl rfl (fun _ => rfl))
    | (exfalso; have := wait (by assumption); omega)

private theorem Clear.file {a : Monitor} (h : Clear a) (e c n) : Clear (FileStep a e c n) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  repeat' split
  all_goals try simp only [pure]
  all_goals first | exact h | (apply Clear.feed; exact h)

private def GoodWait (e : Edge) := ∀ (c : Call) (n : Int), e.call = some c → c.tid = pid1 →
  c.nr = 61 → c.result = some n → 0 ≤ n

open Lean Elab Tactic in
local elab "flag_intro" : tactic => do
  unless (← getMainTarget).isForall do throwError "expected an explicit binder"
  evalTactic (← `(tactic| intro))

set_option maxHeartbeats 4000000 in
private theorem Clear.observe {a : Monitor} {m : Model} {e : Edge} (h : Clear a) (hw : GoodWait e) :
    Clear (observe m a e) := by
  unfold Spec.Gate.observe Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first | exact hb | exact Clear.accept hb _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact Clear.feed hb' (.nsm raw)
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | flag_intro | (split))
        all_goals first
          | exact hb
          | (apply Clear.feed; first | exact hb | exact Clear.feed hb .fatal)
          | exact Clear.file hb _ _ _
          | (apply Clear.request hb; intro num; apply hw _ _ (by assumption) _ num (by assumption);
             simpa using ‹¬ (_ != pid1) = true›)
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

/-- Only a negative PID-1 wait can set the failed-wait bit of a recorded attempt. -/
theorem wait_flag_clear {m : Model} {h : List Edge}
    (good : ∀ e ∈ h, ∀ (c : Call) (n : Int), e.call = some c → c.tid = pid1 →
      c.nr = 61 → c.result = some n → 0 ≤ n) {i : Nat} {q : Attempt} (found : (monAt m h).attempts[i]? = some q) :
    q.waitFailed = false := by
  suffices Clear (monAt m h) from this i q found
  have fold (xs : List Edge) (a : Monitor) (ok : Clear a) (all : ∀ e ∈ xs, GoodWait e) :
      Clear (xs.foldl (fun b e => { (observe m b e) with pos := b.pos + 1 }) a) := by
    induction xs generalizing a with
    | nil => exact ok
    | cons e rest ih =>
      exact ih _ (Clear.observe ok (all e List.mem_cons_self)) (fun x mem => all x (List.mem_cons_of_mem _ mem))
  apply fold _ _ _ good
  intro j q bad
  simp at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
