import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentRows

/-!
# The active attempt across a monitor edge

Only a completed `0x82` send (a `write` to the host peer) closes the active attempt, and a new
attempt starts only when none is active. An edge whose call is not a `write` keeps the active
index when one is set.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active inv_bind_forIn)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The monitor's active attempt is `i`. -/
def ActiveAt (i : Nat) (b : Monitor) : Prop := b.active = some i

theorem active_feed {b : Monitor} {i : Nat} (hb : ActiveAt i b) (input : Input)
    (notSent : ∀ x, input ≠ .sent x) : ActiveAt i (Feed b input) := by
  unfold ActiveAt at hb ⊢
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals first
    | assumption
    | (exfalso; simp_all; done)
    | simp_all

theorem active_modify {b : Monitor} {i : Nat} (hb : ActiveAt i b) (f : Attempt → Attempt) :
    ActiveAt i (ModifyAttempt b f) := (modifyAttempt_active b f).trans hb

/-- Close `ActiveAt i x` for `x` built from an assumed `ActiveAt i b` by structure updates, row
updates and `feed` with an input other than `sent`. -/
macro "active_go" : tactic => `(tactic| repeat' (first
  | assumption
  | (apply active_modify)
  | (apply active_feed <;> first | assumption | (intro _ h; cases h; done) | skip)))

theorem active_accept {b : Monitor} {i : Nat} (hb : ActiveAt i b) (bs : ByteArray) :
    ActiveAt i (acceptBytes b bs) := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals active_go
  all_goals fail "leaf"

theorem active_file {b : Monitor} {i : Nat} (hb : ActiveAt i b) (e : Edge) (c : Call) (n : Int) :
    ActiveAt i (FileStep b e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals active_go
  all_goals fail "leaf"

theorem active_request {b : Monitor} {i : Nat} (hb : ActiveAt i b) (q : Attempt) (e : Edge) (c : Call)
    (n : Int) : ActiveAt i (RequestStep b q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals (try simp only [pure])
  all_goals active_go
  all_goals fail "leaf"

theorem not_write_of_ne {c : Call} (h : c.nr ≠ 1) : ¬ (c.nr == 1) = true := by simpa using h

set_option hygiene false in
/-- Close a leaf of `observe` for `ActiveAt`. -/
macro "active_leaf" : tactic => `(tactic| repeat' (first
  | assumption
  | (apply_assumption; done)
  | (apply active_modify)
  | (apply active_accept)
  | (apply active_file)
  | (apply active_request)
  | (apply active_feed <;> first
      | assumption
      | (intro _ h; cases h; done)
      | (intro _ _; exact not_write_of_ne (calls _ (by assumption)) (by assumption))
      | skip)))

set_option maxHeartbeats 4000000 in
/-- An edge whose call is not a `write` keeps a set active index. -/
theorem observe_active (a : Monitor) (e : Edge) (i : Nat) (act : ActiveAt i a)
    (calls : ∀ c, e.call = some c → c.nr ≠ 1) : ActiveAt i (observe installed a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ act ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals active_leaf
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact active_feed hb' (.nsm raw) (by intro _ h; cases h)
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | active_leaf
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

end ProvableZdr.Gate.Proof.Extra.EngineReplay
