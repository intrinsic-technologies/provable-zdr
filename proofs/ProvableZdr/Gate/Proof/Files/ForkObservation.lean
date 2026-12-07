import ProvableZdr.Gate.Proof.Files.MonitorFeed

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

local syntax "observationPrivate%" ident : term
local macro_rules
  | `(observationPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

private theorem fork_request (a : Monitor) (q e args n) :
    let b := (observationPrivate% requestStep) a q e ⟨pid1,57,args,some n⟩ n
    b.valid = true → PostLaunchMonitor b := by
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep))))
  dsimp only [Id.run,pure,bind]
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  intro _
  apply feed_late
  apply modify_late
  unfold PostLaunchMonitor
  simp_all only [PostLaunch]

/-- Any valid observation of a completed positive PID-1 fork certifies a
post-launch phase, whatever stream or NSM events preceded its call update. -/
theorem observed_fork_post (model : Model) (a : Monitor) (e : Edge) {args n}
    (call : e.call = some ⟨pid1,57,args,some n⟩) (_positive : 0 < n) :
    (observe model a e).valid = true → PostLaunchMonitor (observe model a e) := by
  unfold observe
  dsimp only [Id.run,pure,bind]
  rw [call]
  generalize output : forIn (m := Id) (e.events.filterMap model.vsock.output) a _ = b
  let reqs := (model.nsm.observe e).1
  let replies := (model.nsm.observe e).2
  by_cases queries : (!reqs.isEmpty) = true
  all_goals first | rw [ite_eq_left queries] | rw [ite_eq_right queries]
  all_goals
    generalize nsm : forIn (m := Id) replies _ _ = next
    clear nsm output
    cases next.active with
    | none => simp
    | some i =>
      cases attempt : next.attempts[i]? with
      | none => simp [attempt]
      | some q =>
        cases next.session.phase <;>
          simp [attempt] <;> exact fork_request next q e args n

end ProvableZdr.Gate.Proof.Files
