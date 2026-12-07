import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
import ProvableZdr.Gate.Contracts.Launch.KillResultCases
import ProvableZdr.Gate.Contracts.Sink.Kill
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillKernel

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The saved positive child PID and PID 1's credentials restrict the observed SIGKILL
result to success or ESRCH. -/
theorem killResult {h s w answers u es c n} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1)
    (nr : c.nr = 62) (result : c.result = some n) : n = 0 ∨ n = -3 := by
  have scan := Contracts.Attempt.call_reply rfl seen
  rw [who] at scan
  obtain ⟨ref,_,num,args,value⟩ := scan
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup ref
  obtain ⟨⟨_,_,tid,_,_,_,_,lo,hi,arg,group,family,groupAt,_⟩,sig⟩ :=
    inv.endpoint.refined.kill.pending ref.task ref.entry found (.inl ph) (num.symm.trans nr)
  obtain ⟨init,atInit,owner,_⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (found.symm.trans atInit)
  let raw := Engine.syscallArguments ref.entry.context
  have decoded : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [raw,arg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (raw.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have signed := BitVec.toInt_eq_toNat_of_lt (x := raw.arg1.setWidth 32) (by
    change 2 * (raw.arg1.setWidth 32).toNat < 2^32
    change tid.val < 2^22 at hi
    omega)
  have pos : 1 < (raw.arg1.setWidth 32).toInt := by rw [signed,idNat]; exact_mod_cast lo
  have bound : (raw.arg1.setWidth 32).toInt < pidMaxLimit := by rw [signed,idNat]; exact_mod_cast hi
  have signal : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL := by change ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl
  have curTask : s.external.currentTask? = some ref.task := by
    change s.external.current.bind s.external.task? = _
    rw [show s.external.current = some pid1 from cur]; exact found
  have diff : tid ≠ pid1 := fun same => by rw [same] at lo; exact Nat.lt_irrefl 1 lo
  have sep : tid.toProcessId ≠ .namespaceInit := fun same => diff (congrArg ProcessId.leaderTid same)
  have atGroup : s.external.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some tid.toProcessId := decoded ▸ group
  have cap := KfFields.Pid1Credentials.of_prefix inv (Extra.EngineReplay.sourceMachines inv.sourceFacts) ref
  obtain ⟨r,dispatch,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr,args] at dispatch
  obtain ⟨last,body,_,tasks,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release (body := Kill.execute) rfl dispatch
  have outs := deadline_kill_outcome raw _ ref.task pos bound signal curTask (by rw [cap]; decide) (by
    intro t ht; cases Option.some.inj (atGroup.symm.trans ht); exact ⟨owner ▸ sep,sep⟩) body
  have keep := (Contracts.Sink.kill_child_handler_frame raw cur found owner atGroup groupAt
    (decoded ▸ diff) sep signal (by omega) bound body).1.2.2.2
  have parent : r.kernel.task? pid1 = some ref.task := by simpa only [KernelData.task?, tasks] using keep
  obtain ⟨_, procFacts⟩ := inv.sourceFacts.machine.procs
  have quiet (t) (at_ : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false := by
    cases Option.some.inj (parent.symm.trans at_)
    exact ⟨inv.sourceFacts.machine.pid1.pid1Quiet.not_pending found,
      inv.sourceFacts.machine.childCalls.refresh procFacts.tasks found⟩
  rcases outs with out | out
  all_goals
    obtain ⟨caller,after⟩ := Contracts.Attempt.complete_returns out quiet done_
    rw [after,Contracts.Attempt.callValue_resumed] at value
    simp only [value,Option.map_some,Option.some.injEq] at result
    subst n
    decide

end ProvableZdr.Gate.Proof.Sub.PostForkRows
