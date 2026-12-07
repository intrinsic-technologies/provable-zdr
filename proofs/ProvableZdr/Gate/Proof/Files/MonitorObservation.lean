import ProvableZdr.Gate.Proof.Files.MonitorFeed

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

set_option maxRecDepth 8192

private abbrev Late := PostLaunchMonitor

local syntax "observationPrivate%" ident : term
local macro_rules
  | `(observationPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_observation " ident : tactic
local macro_rules
  | `(tactic| unfold_observation $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))))

set_option maxHeartbeats 1600000 in
theorem request_step_post (a : Monitor) (q e c n) (old : Late a) :
    Late ((observationPrivate% requestStep) a q e c n) := by
  unfold_observation requestStep
  dsimp only [Id.run,pure,bind]
  repeat' first
    | with_reducible exact old
    | with_reducible apply feed_late
    | with_reducible apply modify_late
    | split

private theorem file_late (a : Monitor) (e c n) (old : Late a) :
    Late ((observationPrivate% fileStep) a e c n) := by
  unfold_observation fileStep
  dsimp only [Id.run,pure,bind]
  repeat' first | exact old | apply feed_late | split

private def loopGood : ForInStep Monitor → Prop
  | .done a | .yield a => Late a

private theorem branch_good (p : Prop) [Decidable p] (x y : ForInStep Monitor)
    (left : loopGood x) (right : loopGood y) : loopGood (if p then x else y) := by
  split <;> assumption

private theorem loop_late {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor)) (old : Late a)
    (keep : ∀ x b, Late b → loopGood (f x b)) :
    Late (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact old
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := keep x a old
    cases tag : f x a with
    | done b => rw [tag] at next; exact next
    | yield b => rw [tag] at next; exact ih _ next

private theorem accept_late (a : Monitor) (bytes) (prior : Late a) :
    Late (acceptBytes a bytes) := by
  change PostLaunch (acceptBytes a bytes).session.phase; rw [accept_session]; exact prior

private theorem late_if (c : Prop) [Decidable c] (x y : Monitor)
    (left : Late x) (right : Late y) : Late (if c then x else y) := by
  split <;> assumption

/-- Process incoming VSOCK output and NSM replies before inspecting the call. -/
local macro "observe_inputs " model:ident a:ident e:ident old:ident next:ident current:ident : tactic =>
  `(tactic| first
    |
      unfold observe
      dsimp only [Id.run,pure,bind]
      generalize output : forIn (m := Id) (($e).events.filterMap ($model).vsock.output) $a _ = b
      have prior : Late b := by
        rw [← output]
        apply loop_late _ _ _ $old
        intro ev m late
        cases ev <;> dsimp only [pure]
        all_goals repeat' first | with_reducible apply branch_good | exact late | exact accept_late _ _ late
      let reqs := (($model).nsm.observe $e).1
      let replies := (($model).nsm.observe $e).2
      by_cases queries : (!reqs.isEmpty) = true
      all_goals first | rw [ite_eq_left queries] | rw [ite_eq_right queries]
      all_goals
        generalize nsm : forIn (m := Id) replies _ _ = $next
        have $current : Late $next := by
          rw [← nsm]
          apply loop_late
          · exact prior
          exact fun _ _ before => feed_late _ _ before
        clear nsm
    )

set_option maxHeartbeats 1600000 in
theorem observe_post_launch (model : Model) (a : Monitor) (e : Edge) (old : Late a) :
    Late (observe model a e) := by
  observe_inputs model a e old next current
  all_goals
    repeat' first
      | with_reducible exact current
      | with_reducible apply feed_late
      | with_reducible apply request_step_post
      | with_reducible apply file_late
      | with_reducible apply late_if
      | split

/-- A valid PID-1 write to the model descriptor is observed before launch.
Socket and NSM events on this same edge preserve the post-launch restriction. -/
theorem observed_write_before_launch (model : Model) (a : Monitor) (e : Edge) {c f}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7) (old : Late a) :
    (observe model a e).valid = false := by
  observe_inputs model a e old next current
  all_goals
    rw [call]
    cases phase : next.session.phase <;>
      first
      | (exfalso; change PostLaunch next.session.phase at current; rw [phase] at current; exact current)
      | simp [pid,nr,file,target]

end ProvableZdr.Gate.Proof.Files
