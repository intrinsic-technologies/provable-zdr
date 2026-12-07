import ProvableZdr.Gate.Contracts.Cleanup.PauseMachine
import ProvableZdr.Gate.Proof.Machine.Pid1PauseWait
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser

/-- The pause reply blocks PID 1 without changing the image. An accepted retry
cannot be a paused PID 1 because the saved wait is quiet. -/
theorem machine_pause {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 34) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  rcases Contracts.Attempt.call_cases call with ⟨a,decision,_⟩ | ⟨a,decision⟩
  · change d = .reply a at decision
    subst d
    obtain ⟨ref,found,num,_⟩ := Contracts.Attempt.call_reply rfl call
    revert ref found num
    rw [pid]
    intro ref found num _
    have op : Engine.syscallNumber ref.entry.context = 34 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    cases a with
    | nil =>
      obtain ⟨target,accepted,machine⟩ := Cleanup.pid1_pause_machine inv found op
      rw [step] at accepted
      cases accepted
      exact machine
    | cons hd tl =>
      have rejected := Cleanup.pid1_pause_reply_frame inv.endpoint.pid1Quiet found op
        (inv.endpoint.pid1Process.seccomp ref) (hd :: tl)
      rw [rejected] at step
      contradiction
  · change d = .resume c.tid a at decision
    rw [pid] at decision
    subst d
    obtain ⟨_,task,en,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume rfl call
    have op : Engine.syscallNumber en.context = 34 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    have pause := pid1_pause_wait src.prefixMachine inv task en wait found blocked op
    subst wait
    obtain ⟨_,_,_,_,_,off⟩ := Files.resumed_blocked_task step
    rw [Cleanup.pid1_pause_reject_resume a found blocked off (src.machine.pid1.pid1Quiet.not_pending found)] at step
    contradiction

end ProvableZdr.Gate.Proof.QuietRest
