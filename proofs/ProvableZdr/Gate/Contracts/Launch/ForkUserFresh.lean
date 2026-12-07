import LinuxUserProofs.VM.KvmRelease
import ProvableZdr.Gate.Contracts.Launch.ForkReply
import ProvableZdr.Gate.Contracts.Launch.ForkReplyAnswer
import ProvableZdr.Gate.Contracts.Launch.ForkParentFrame
import ProvableZdr.Gate.Contracts.Launch.ReturnPhase

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

/-- A pending PID-1 fork always completes in user mode. The observed RAX
comes from the accepted raw handler on the same answer list. -/
theorem fork_reply_returns_user {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Engine.step P s (.reply answers) = .next u es)
    : ∃ v last, Fork.execute.run {kernel := s.external,answers,cpu := Engine.cpuInfo P} = .ok (v,last) ∧
      (u.external.task? pid1).map Task.phase = some .user ∧
      (Machine.ThreadContext.capture u).get .rax = v := by
  obtain ⟨r,v,dispatch,out,_,done⟩ := fork_reply_dispatch inv pending nr ran
  obtain ⟨word,ret,last,raw⟩ := fork_syscall_execution dispatch
  cases Outcome.returns.inj (out.symm.trans ret)
  obtain ⟨parentTask,current,files,kvm⟩ := fork_parent_frame call.selected raw
  change (last.kernel.task? pid1).map forkSettled = (s.external.task? pid1).map forkSettled at parentTask
  have clean : VM.NoKvm last.kernel := ⟨fun i f lookup =>
    inv.endpoint.noKvm.files i f (files ▸ lookup),kvm ▸ inv.endpoint.noKvm.vms⟩
  have present : last.kernel.currentTask?.isSome = true := by
    simp only [KernelData.currentTask?,current,call.selected,Option.bind_some]
    have kept := congrArg Option.isSome parentTask
    simp only [Option.isSome_map] at kept
    rw [kept, Option.get_mem call.present]
    rfl
  have body : (Outcome.returns <$> Fork.execute).run
      {kernel := s.external,answers,cpu := Engine.cpuInfo P} = .ok (.returns v,last) := by
    rw [StateT.run_map,raw]
    rfl
  have actual := VM.withDriverReleaseOnReturn_run_returns _ _ _ _ body clean.allKvmReferenced present
  have site : catalog.lookup (57 : BitVec 64) = some (Handler.returning fun _ => Fork.execute) := rfl
  unfold Syscalls.execute at dispatch
  rw [site] at dispatch
  change runOutcome _ _ (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)) _ = _ at dispatch
  have kernel : r.kernel = last.kernel := by
    cases left : last.answers.isEmpty <;>
      simp [runOutcome,actual,left,bind,Except.bind,pure,Except.pure,throw] at dispatch
    subst r
    rfl
  have same : (r.kernel.task? pid1).map forkSettled = (s.external.task? pid1).map forkSettled :=
    kernel ▸ parentTask
  obtain ⟨live,rax⟩ := syscall_return_user out (fun t lookup => by
    obtain ⟨t0, found, eq0⟩ := forkSettled_found same lookup
    have quiet0 := inv.endpoint.pid1Quiet.not_pending found
    rw [eq0]
    exact quiet0) done
  exact ⟨v,last,raw,live,rax⟩

end ProvableZdr.Gate.Proof
