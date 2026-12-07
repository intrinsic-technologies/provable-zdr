import ProvableZdr.Gate.Contracts.Wire.Memory
import ProvableZdr.Gate.Contracts.Cleanup.Quiet
import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.Proof.Files.SignalActions

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUserProofs
open LinuxUser.Syscalls.Socket.Message

/-- On PID 1's ordinary resume the VSOCK write starts at the saved iterator. -/
theorem quiet_resume_send (k : KernelData) (task : Task) (entry : SyscallEntry) (it : SocketTransfer)
    (answers : List Answer) (cpu : CpuInfo) (quiet : task.signalPending = false) :
    let ctx : Context := ⟨resumeKernel k task entry,answers,[],some [],cpu⟩
    (Socket.Vsock.resumeTransfer it true false).run ctx = (Socket.Vsock.send it).run ctx := by
  intro ctx
  have active : ctx.kernel.currentTask? = some {task with phase := .syscall entry} := by
    change (resumeKernel k task entry).task? pid1 = _
    simp [resumeKernel,task?_setTask]
  have cur : getCurrentTask.run ctx = .ok ({task with phase := .syscall entry},ctx) := by
    simp [getCurrentTask,StateT.run_bind,active]; rfl
  have ordinary : ({task with phase := .syscall entry} : Task).signalPending = false := quiet
  simp [Socket.Vsock.resumeTransfer,StateT.run_bind,cur,ok_bind,ordinary]

/-- Global init drops SIGPIPE and leaves the calling task and packet intact. -/
theorem pid1_drops_sigpipe {ctx : Context} {task : Task} (current : ctx.kernel.current = some pid1)
    (row : ctx.kernel.task? pid1 = some task) (facts : Pid1ProcessFacts ctx.kernel)
    (quiet : Cleanup.Pid1SignalsQuiet ctx.kernel) (actions : Proof.Files.defaultActions ctx.kernel) :
    (Tkill.send pid1 task Signal.SIGPIPE Signal.SI_USER).run ctx = .ok (.returns 0,ctx) := by
  obtain ⟨old,found,pid,alive,_⟩ := facts.task
  cases Option.some.inj (row.symm.trans found)
  obtain ⟨p,group,_,_,_⟩ := facts.group
  have selected : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,current,found]
  have process : ctx.kernel.currentProcess? = some p := by simp [KernelData.currentProcess?,selected,pid,group]
  have mask := (quiet.task task found).2.2
  have actionRun : (SendSignal.action p Signal.SIGPIPE).run ctx = .ok (p.action Signal.SIGPIPE,ctx) := by
    unfold SendSignal.action
    rfl
  have discard : (SendSignal.discardInitStop task.process Signal.SIGPIPE).run ctx = .ok (false,ctx) := rfl
  have unblocked : Signal.member task.blockedSignals Signal.SIGPIPE = false := by rw [mask]; rfl
  have ignored : (SendSignal.ignored ctx.kernel task.process false (p.action Signal.SIGPIPE) Signal.SIGPIPE).run ctx =
      .ok (true,ctx) := by
    rw [pid]
    rcases actions _ _ group Signal.SIGPIPE with default | ignore
    · simp [SendSignal.ignored,facts.unkillable,default]
      rfl
    · simp [SendSignal.ignored,facts.unkillable,Signal.Action.ignores,ignore,Signal.SIG_IGN,Signal.SIG_DFL]
      rfl
  have cur : getCurrentTask.run ctx = .ok (task,ctx) := by simp [getCurrentTask,StateT.run_bind,selected]; rfl
  have grp : getProcess.run ctx = .ok (p,ctx) := by simp [getProcess,StateT.run_bind,process]; rfl
  have prepare : (SendSignal.prepare pid1 task Signal.SIGPIPE Signal.SI_USER).run ctx = .ok (.dropped 0,ctx) := by
    simp only [SendSignal.prepare,StateT.run_bind,StateT.run_get,pure_bind,cur,grp,ok_bind,alive,Option.isSome_none,
      Bool.false_eq_true,ite_false,discard,actionRun,unblocked,ignored,ite_true]
    rfl
  change Tkill.send _ _ _ _ ctx = _
  change SendSignal.prepare _ _ _ _ ctx = _ at prepare
  simp [Tkill.send,bind,StateT.bind,prepare,Except.bind,pure,StateT.pure,Except.pure]

/-- At byte zero a closed stream returns EPIPE. PID 1 drops its own
unblocked SIGPIPE under either of its reachable signal dispositions. -/
theorem pid1_broken_pipe {ctx : Context} (flags : BitVec 32)
    (current : ctx.kernel.current = some pid1) (facts : Pid1ProcessFacts ctx.kernel)
    (quiet : Cleanup.Pid1SignalsQuiet ctx.kernel) (actions : Proof.Files.defaultActions ctx.kernel) :
    (Stream.brokenPipe 0 flags).run ctx = .ok (.returns Errno.EPIPE.result,ctx) := by
  obtain ⟨task,found,_⟩ := facts.task
  have selected : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,current,found]
  have cur : getCurrentTask.run ctx = .ok (task,ctx) := by simp [getCurrentTask,StateT.run_bind,selected]; rfl
  have dropped := pid1_drops_sigpipe current found facts quiet actions
  have tid : getCurrent.run ctx = .ok (pid1,ctx) := by simp [getCurrent,StateT.run_bind,current]; rfl
  unfold Stream.brokenPipe
  by_cases signal : flags &&& MSG_NOSIGNAL = 0#32 <;>
    simp [signal,StateT.run_bind,tid,cur,dropped,ok_bind] <;> rfl

private theorem resume_broken_pipe {k : KernelData} {task : Task} {entry : SyscallEntry} {answers cpu}
    (found : k.task? pid1 = some task) (facts : Pid1ProcessFacts k) (silent : Cleanup.Pid1SignalsQuiet k)
    (actions : Proof.Files.defaultActions k) (flags : BitVec 32) :
    (Socket.Stream.brokenPipe 0 flags).run ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .ok (.returns Errno.EPIPE.result,⟨resumeKernel k task entry,answers,[],some [],cpu⟩) := by
  let base := resumeKernel k task entry
  let active : Task := {task with phase := .syscall entry}
  have present : base.task? pid1 = some active := by simp [base,resumeKernel,active,task?_setTask]
  obtain ⟨t,lookup,pid,_,filters⟩ := facts.task
  cases Option.some.inj (lookup.symm.trans found)
  have parent : Pid1ProcessFacts base :=
    ⟨facts.rootNamespace,facts.reaper,⟨active,present,pid,rfl,filters⟩,facts.group⟩
  have quiet : Cleanup.Pid1SignalsQuiet base := by
    refine ⟨?_,silent.group⟩
    intro u hit
    cases Option.some.inj (hit.symm.trans present)
    exact silent.task task found
  exact pid1_broken_pipe flags rfl parent quiet actions

/-- A retry on a closed write side returns the prior byte count or EPIPE. In either case PID 1
leaves the calling context intact. -/
theorem resumed_send_shutdown {k : KernelData} {task entry it id sock peer q answers cpu}
    (found : k.task? pid1 = some task) (facts : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (actions : Proof.Files.defaultActions k)
    (conn : Connected ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ it id sock peer q)
    (closed : (sock.shutdown.write || q.peerReadShut) = true) :
    (Socket.Vsock.send it).run ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .ok (.returns (if it.completed == 0 then Errno.EPIPE.result else BitVec.ofNat 64 it.completed),
        ⟨resumeKernel k task entry,answers,[],some [],cpu⟩) := by
  let ctx : Context := ⟨resumeKernel k task entry,answers,[],some [],cpu⟩
  unfold Socket.Vsock.send
  change (vsockHeld it.file >>= _).run ctx = _
  rw [StateT.run_bind,conn.held,ok_bind]
  by_cases zero : it.completed = 0
  · have pipe := resume_broken_pipe (entry := entry) (answers := answers) (cpu := cpu) found facts quiet actions it.flags
    simp only [closed,zero,ite_true,beq_self_eq_true]
    exact pipe
  · simp [closed,zero,Socket.Stream.brokenPipe,Socket.Stream.stopped]
    rfl

end ProvableZdr.Gate.Contracts.Wire
