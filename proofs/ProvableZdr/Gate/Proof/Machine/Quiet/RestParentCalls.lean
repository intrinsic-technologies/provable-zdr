import ProvableZdr.Gate.Proof.Machine.Quiet.RestLiveDrain
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Contracts.Attempt
set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt

private theorem fork_changes_phase {s : Session} {k i x y} (atFork : s.phase = .forking k i x y)
    (ok : Bool) : (Spec.Gate.step s (.forkResult ok)).phase ≠ s.phase := by
  rw [atFork]
  cases ok <;> unfold Spec.Gate.step <;> rw [advance_def] <;> simp only [atFork]
  · rw [noChild_def, sealBeforeSleep_def]
    split
    · rw [drain_quiet _ _ (by simp [pause_def, reading_def]), pause_def]
      simp
    · rw [drain_quiet _ _ (by simp [emit_def, reading_def]), emit_def, emit_def]
      simp
  · rw [drain_quiet _ _ (by simp [emit_def, reading_def]), emit_def]
    simp

private theorem fork_result {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) {c : Call} (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) : ∃ n, c.result = some n := by
  obtain ⟨tid, cnr, args, cres⟩ := c
  change tid = pid1 at who
  subst who
  change cnr = 57 at nr
  subst nr
  rcases call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
  · change d = .reply a at dec
    subst dec
    obtain ⟨ref, pending, number, _, result⟩ := call_reply rfl call
    have fork : Engine.syscallNumber ref.entry.context = 57 := BitVec.eq_of_toNat_eq number.symm
    obtain ⟨_, _, _, live, _⟩ := fork_reply_returns_user inv pending fork step
    obtain ⟨task, found, user⟩ := Option.map_eq_some_iff.mp live
    change cres = _ at result
    rw [result]
    change ∃ n, Option.map BitVec.toInt (callValue u pid1) = some n
    simp [callValue, found, user]
  · change d = .resume pid1 a at dec
    obtain ⟨_, task, entry, wait, found, blocked, number, _⟩ := call_resume dec call
    exact (mi.pid1Ctx.blocked_number found blocked number.symm).elim

/-- A quiet call is never PID 1's fork. A fork reply always returns, and either
result leaves the forking phase; a PID-1 resume cannot be a blocked fork. -/
theorem quiet_not_fork {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    {i q} (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q)
    {c : Call} (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) : c.nr ≠ 57 := by
  intro nr
  let a := monAt installed h
  obtain ⟨n, res⟩ := fork_result inv mi step call who nr
  have kept := kept_of_quiet quiet
  have good := kept.valid.trans inv.endpoint.monitor
  have phase := congrArg Session.phase kept.session
  change (observe installed a _).session.phase = a.session.phase at phase
  change (observe installed a _).valid = true at good
  change a.active = some i at active
  change a.attempts[i]? = some q at row
  cases ph : a.session.phase
  case forking =>
    simp [observe, call, who, nr, res, quiet.1, quiet.2.1, active, row, ph, Id.run, bind, pure, forIn,
      request_step_eq] at good phase
    split at good
    · contradiction
    · rename_i passed
      simp only [passed, ↓reduceIte] at phase
      have phaseUpdate (f : Attempt → Attempt) (ok : Bool) :
          (Feed (ModifyAttempt a f) (.forkResult ok)).session = Spec.Gate.step a.session (.forkResult ok) := by
        rw [modifyAttempt_active f active,
          feed_active (a := {a with attempts := a.attempts.modify i f}) (i := i) active (fun g next => by simp [ph])]
      rw [phaseUpdate] at phase
      exact fork_changes_phase ph _ (phase.trans ph.symm)
  all_goals simp [observe, call, who, nr, res, quiet.1, quiet.2.1, active, row, ph, Id.run, bind, pure, forIn,
    request_step_eq] at good

end ProvableZdr.Gate.Proof.QuietRest
