import ProvableZdr.Gate.Proof.Sub.SealSite.ChildGateIssue

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

private theorem classified_privileged {tid s u} (issued : Attempt.classify tid s = .syscall u) :
    u.CPL ≠ 3 := by
  unfold Attempt.classify at issued
  repeat' split at issued <;> try contradiction
  all_goals cases issued <;> assumption

private theorem restarted_privileged (tid : Tid) (tsc : BitVec 64) (fault : Bool) (fuel : Nat)
    (s u : KernelState) (fail : Option Nat) (bits : List Bool)
    (issued : Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits s = .syscall u) :
    u.CPL ≠ 3 := by
  induction fuel generalizing s fail bits with
  | zero => rw [Attempt.runRestarting] at issued; cases issued
  | succ fuel ih =>
    rw [Attempt.runRestarting] at issued
    split at issued <;> try contradiction
    split at issued <;> try contradiction
    rename_i after _
    cases classified : Attempt.classify tid after with
    | trap trap stopped =>
      rw [classified] at issued
      dsimp only at issued
      split at issued
      · exact ih _ _ _ issued
      · split at issued <;> first | exact ih _ _ _ issued | contradiction
    | syscall next =>
      rw [classified] at issued
      cases issued
      exact classified_privileged classified
    | _ => simp [classified] at issued

/-- Even when instruction fetch had to restart, syscall entry saves the task in kernel mode. -/
private theorem issued_target {s mid u tid i} (owner : KernelData.UserExecution s.external tid)
    (lookup : s.external.userExecution? tid = some owner)
    (issued : Attempt.run P s owner i = .syscall mid)
    (step : Engine.step P s (.run i) = .next u []) :
    u.CPL ≠ 3 ∧ ∃ task entry, u.external.task? tid = some task ∧ task.phase = .syscall entry := by
  have privileged : mid.CPL ≠ 3 := by
    unfold Attempt.run at issued
    split at issued
    · cases issued
    · exact restarted_privileged _ _ _ _ _ _ _ _ issued
  simp only [Engine.step, owner.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, lookup, issued] at step
  cases post : mid.external.userExecution? tid with
  | none => rw [post] at step; cases step
  | some caller =>
    rw [post] at step
    cases step
    exact ⟨privileged, { caller.task with phase := .syscall ⟨Machine.ThreadContext.capture mid⟩ }, _,
      by simp [task?_setTask], rfl⟩

theorem issue_not_ready {s mid u tid i} (owner : KernelData.UserExecution s.external tid)
    (lookup : s.external.userExecution? tid = some owner)
    (issued : Attempt.run P s owner i = .syscall mid)
    (step : Engine.step P s (.run i) = .next u [])
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) : False :=
  (issued_target owner lookup issued step).1 (VM.ReadyToStepAt.cpl ready)

theorem issue_not_live {s mid u tid i} (owner : KernelData.UserExecution s.external tid)
    (lookup : s.external.userExecution? tid = some owner)
    (issued : Attempt.run P s owner i = .syscall mid)
    (step : Engine.step P s (.run i) = .next u []) (user : taskResume? u tid = some (live u)) : False := by
  obtain ⟨task, entry, row, pending⟩ := (issued_target owner lookup issued step).2
  simp [taskResume?, row, pending, live] at user

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
