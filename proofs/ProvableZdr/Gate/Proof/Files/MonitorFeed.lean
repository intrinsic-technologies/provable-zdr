import ProvableZdr.Gate.Proof.Files.MonitorPhase

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

set_option maxRecDepth 8192

abbrev PostLaunchMonitor (a : Monitor) := PostLaunch a.session.phase

local syntax "observationPrivate%" ident : term
local macro_rules
  | `(observationPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_observation " ident : tactic
local macro_rules
  | `(tactic| unfold_observation $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))))

private theorem modify_session (a : Monitor) (f : Attempt → Attempt) :
    ((observationPrivate% modifyAttempt) a f).session = a.session := by
  unfold_observation modifyAttempt
  split <;> rfl

private theorem feed_session (a : Monitor) (input : Input) :
    ((observationPrivate% feed) a input).session = step a.session input := by
  unfold_observation feed
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [modify_session] | split

theorem accept_session (a : Monitor) (bytes) : (acceptBytes a bytes).session = a.session := by
  unfold acceptBytes
  dsimp only [Id.run,pure,bind]
  repeat' first | rfl | rw [modify_session] | split

theorem feed_late (a : Monitor) (input : Input) (prior : PostLaunchMonitor a) :
    PostLaunchMonitor ((observationPrivate% feed) a input) := by
  unfold PostLaunchMonitor
  rw [feed_session]
  exact session_post_launch input prior

theorem modify_late (a : Monitor) (f : Attempt → Attempt) (prior : PostLaunchMonitor a) :
    PostLaunchMonitor ((observationPrivate% modifyAttempt) a f) := by
  unfold PostLaunchMonitor; rw [modify_session]; exact prior

end ProvableZdr.Gate.Proof.Files
