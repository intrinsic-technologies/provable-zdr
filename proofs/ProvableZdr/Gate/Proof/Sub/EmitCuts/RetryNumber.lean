import ProvableZdr.Gate.Proof.Sub.EmitCuts.WaitReturn
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Contracts.Cleanup.Timer

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- PID 1 receives no EINTR from either sleep path. Entry can block or return
EINVAL/EFAULT; its quiet resume returns zero. -/
theorem sleep_not_interrupted_of_stop {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (stop : Extra.KernelStop h s) (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 230) : c.result ≠ some (-4) := by
  intro bad
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨p,hit,num,args,value⟩ := Contracts.Attempt.call_reply rfl seen
    revert p hit num args value
    rw [pid]
    intro p hit num _ value
    obtain ⟨r,ran,finish⟩ := launch_reply_dispatch inv hit step
    have quiet := (Fields.Pid1.replyHandler inv mi p hit ran).1.quiet
    rw [show Engine.syscallNumber p.entry.context = 230 from BitVec.eq_of_toNat_eq (num.symm.trans nr)] at ran
    have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute
        (Time.Nanosleep.Arguments.decode raw))) := rfl
    obtain ⟨last,body,_,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
    have options := KernelFrame.stack_retries (Q := fun out _ =>
        out = .returns Errno.EFAULT.result ∨ out = .returns Errno.EINVAL.result ∨ out = .blocked)
      (fun {_ _ _} _ exec => Cleanup.nanosleep_entry_outcomes _ exec) body
    rcases options with fault | invalid | blocked
    · obtain ⟨user,rax,_⟩ := Cleanup.completed_reply_value fault (fun _ h => quiet.not_pending h) finish
      have actual := Cleanup.observed_completed_result seen (pid ▸ user) rax
      rw [actual] at bad
      exact (by decide : some Errno.EFAULT.result.toInt ≠ some (-4 : Int)) bad
    · obtain ⟨user,rax,_⟩ := Cleanup.completed_reply_value invalid (fun _ h => quiet.not_pending h) finish
      have actual := Cleanup.observed_completed_result seen (pid ▸ user) rax
      rw [actual] at bad
      exact (by decide : some Errno.EINVAL.result.toInt ≠ some (-4 : Int)) bad
    · obtain ⟨_,timer,_,_,⟨restart,row⟩,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
        ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_handler_rows) p ran blocked
      have empty := Contracts.Attempt.complete_blocked blocked (fun t found => by
        cases Option.some.inj (row.symm.trans found)
        exact ⟨_,.sleep timer,rfl⟩) finish
      change c.result = (Contracts.Attempt.callValue u pid1).map BitVec.toInt at value
      simp [value,empty] at bad
  · change d = .resume c.tid a at dec
    subst d
    have zero := SealSite.resume_sleep_result mi stop step seen pid nr bad
    contradiction

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
