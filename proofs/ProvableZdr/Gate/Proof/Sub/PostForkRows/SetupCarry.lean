import ProvableZdr.Gate.Proof.Sub.PostForkRows.DrainState
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitorSource

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser Contracts.Attempt
set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Modify" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Req" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "File" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private structure Good (a : Monitor) : Prop where
  rows : ∀ i q, a.active = some i → a.attempts[i]? = some q → q.setupFailed = false

/-- A completed syscall which cannot record a setup failure. -/
def GoodResult (nr : Nat) (n : Int) : Prop :=
  (nr = 293 → 0 ≤ n) ∧ (nr = 1 → 0 < n) ∧ (nr = 3 → 0 ≤ n)

def Safe (e : Edge) : Prop :=
  ∀ c n, e.call = some c → c.tid = pid1 → c.result = some n → GoodResult c.nr n

theorem safe_of_other {e : Edge} (away : ∀ c, e.call = some c → c.tid = pid1 → c.nr ∉ [293,1,3]) : Safe e := by
  intro c n seen pid _
  have no := away c seen pid
  exact ⟨fun eq => (no (by simp [eq])).elim,fun eq => (no (by simp [eq])).elim,fun eq => (no (by simp [eq])).elim⟩

private theorem Good.same {a b : Monitor} (h : Good a) (rs : b.attempts = a.attempts)
    (ac : b.active = a.active) : Good b := ⟨fun i q act row => h.rows i q (ac.symm.trans act) (rs ▸ row)⟩

private theorem Good.feed {a : Monitor} (h : Good a) (input : Input) : Good (Feed a input) := by
  constructor
  intro i q ac row
  rcases (privconst% ProvableZdr.Gate.Proof.Sub.PostForkRows.DrainState
    ProvableZdr.Gate.Proof.Sub.PostForkRows.DrainState.feedRows) a input with idle | ⟨fresh,push⟩ | ⟨act,rows⟩
  · cases idle.symm.trans ac
  · cases Option.some.inj (fresh.symm.trans ac)
    rw [push,Array.getElem?_push] at row
    simp at row
    subst q
    rfl
  · exact h.rows i q (act.symm.trans ac) (rows ▸ row)

private theorem Good.mod {a : Monitor} (h : Good a) (f : Attempt → Attempt)
    (same : ∀ q, (f q).setupFailed = q.setupFailed) : Good (Modify a f) := by
  constructor
  intro i q act row
  rw [modifyAttempt_active] at act
  rw [modifyAttempt_get,act] at row
  obtain ⟨old,found,rfl⟩ : ∃ old, a.attempts[i]? = some old ∧ f old = q := by simpa using row
  exact (same old).trans (h.rows i _ act found)

private theorem Good.feedMod {a : Monitor} (h : Good a) (f : Attempt → Attempt) (input : Input)
    (same : ∀ q, (f q).setupFailed = q.setupFailed) : Good (Feed (Modify a f) input) :=
  (h.mod f same).feed input

private theorem Good.accept {a : Monitor} (h : Good a) (bs : ByteArray) : Good (acceptBytes a bs) := by
  unfold acceptBytes; simp only [Id.run]; repeat' split
  all_goals try inv_pure_step
  all_goals first
    | exact h.same rfl rfl
    | (apply Good.mod <;> first | exact h.same rfl rfl | (intro; rfl))

set_option maxHeartbeats 1000000 in
private theorem Good.request {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (h : Good a) (safe : GoodResult c.nr n) : Good (Req a q e c n) := by
  rw [requestStep_def]; generalize requestDeadlines = rd; dsimp only [Id.run]
  repeat' split
  all_goals try inv_pure_step
  all_goals first
    | exact h
    | exact h.same rfl rfl
    | exact h.feed _
    | exact h.mod _ (fun _ => rfl)
    | exact h.feedMod _ _ (fun _ => rfl)
    | (apply Good.feed; exact Good.same
        (h.mod (fun x => {x with kill := some n, cleanupKilled := true}) (fun _ => rfl)) rfl rfl)
    | skip
  all_goals try (simp_all [GoodResult] <;> omega)
  all_goals done

private theorem Good.file {a : Monitor} {e : Edge} {c : Call} {n : Int} (h : Good a) : Good (File a e c n) := by
  rw [fileStep_def]; simp only [Id.run]; repeat' split
  all_goals first | exact h | exact h.same rfl rfl | exact h.feed _ | (apply Good.feed; exact h.same rfl rfl)

set_option maxHeartbeats 1200000 in
private theorem Good.observe {a : Monitor} {m : Model} {e : Edge} (h : Good a) (safe : Safe e) :
    Good (observe m a e) := by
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
      · intro raw b' hb'; exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb
          | exact hb.same rfl rfl
          | exact hb.feed _
          | (apply Good.feed; exact hb.same rfl rfl)
          | (apply Good.feed; exact (hb.feed .fatal).same rfl rfl)
          | exact hb.file
          | (apply hb.request; apply safe <;> first | assumption | simpa using ‹¬ (_ != pid1) = true›)
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.same rfl rfl)
      · exact hJ _ _ hb

/-- No syscall in the segment can set the active preparation error flag. -/
theorem carry {h : List Edge} (tail : List Edge) (old : Pid1Prov.ActiveSetupPassed h)
    (safe : ∀ e ∈ tail, Safe e) : Pid1Prov.ActiveSetupPassed (h ++ tail) := by
  induction tail generalizing h with
  | nil => simpa using old
  | cons e rest ih =>
    have first : Good (monAt installed (h ++ [e])) := by
      rw [show monAt installed (h ++ [e]) = {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} by
        simp [monAt,monitor,List.foldl_append]]
      exact Good.same (Good.observe (a := monAt installed h) (m := installed) ⟨old⟩ (safe e List.mem_cons_self)) rfl rfl
    simpa using ih (h := h ++ [e]) first.rows (fun x m => safe x (List.mem_cons_of_mem _ m))

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
