import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WritePipeReader
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteClosed
import ProvableZdr.Gate.Proof.Machine.Extra.PipeChildGroup
import ProvableZdr.Gate.Contracts.Wire.SendRetryShutdown

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

set_option quotPrecheck false
local notation "NotifyAfter" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

private def afterSignal (id : PipeId) (out : Outcome) : SysM Outcome := do
  NotifyAfter id true
  if out matches .exits then return .exits
  return .returns (WriteResult 0 .EPIPE)

private theorem initialClosedRun {c : Context} {file opened id pipe tid t} (b n : BitVec 64)
    (live : c.kernel.pipe? id = some pipe) (closed : c.kernel.pipeHasReader id = false)
    (pos : min n.toNat Files.maxRwCount ≠ 0)
    (current : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t) :
    (Pipe.write file opened id b n).run c =
      (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER >>= afterSignal id).run c := by
  have on : getCurrent.run c = .ok (tid,c) := by simp [getCurrent,StateT.run_bind,current]; rfl
  have task : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,StateT.run_bind,row]; rfl
  unfold Pipe.write
  simp only [beq_eq_false_iff_ne.mpr pos,Bool.false_eq_true,ite_false]
  rw [Contracts.Reply.pipe_write_pass_def,StateT.run_bind,pipe_lookup_run live,Contracts.Wire.ok_bind]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,closed,Bool.not_false,ite_true,on,task,Contracts.Wire.ok_bind]
  rfl

private theorem notifiedReturn (id : PipeId) {c k : Context} {t} (v : BitVec 64)
    (row : c.kernel.currentTask? = some t) (clean : VM.NoKvm c.kernel) :
    AttemptResult k ((afterSignal id (.returns v)).run c) :=
  ⟨t,row,(VM.noKvm_mapEpolls clean _).files,clean.vms⟩

/-- With no reader, the scalar handler drops SIGPIPE for PID 1. The child
can also queue the signal or enter group exit. -/
theorem scalarPipeWriteClosed {h s k tid entry t pipe file opened id} (c : Context) (b n : BitVec 64)
    (src : SourceFacts h s) (growth : KernelFrame.Grows s.external k) (same : c.kernel = k)
    (on : s.external.current = some tid) (found : s.external.task? tid = some t)
    (phase : t.phase = .syscall entry) (live : c.kernel.pipe? id = some pipe)
    (closed : c.kernel.pipeHasReader id = false) (clean : VM.NoKvm c.kernel) (active : c.failedGrowths ≠ none) :
    AttemptResult c ((Pipe.write file opened id b n).run c) := by
  have fields := same.trans (CopyGrowth.kernel_after_growth growth)
  have cur : c.kernel.current = some tid := by rw [fields]; exact on
  have hit : c.kernel.task? tid = some t := by rw [fields]; exact found
  have row : c.kernel.currentTask? = some t := by simp [KernelData.currentTask?,cur,hit]
  by_cases zero : min n.toNat Files.maxRwCount = 0
  · simp only [Pipe.write,zero,beq_self_eq_true,ite_true,StateT.run_pure]
    exact ⟨t,row,clean⟩
  rw [initialClosedRun b n live closed zero cur row,StateT.run_bind]
  by_cases parent : tid = pid1
  · subst tid
    have facts : Pid1ProcessFacts c.kernel := by
      rw [fields]
      exact ⟨src.machine.pid1.pid1Process.rootNamespace,src.machine.pid1.pid1Process.reaper,
        src.machine.pid1.pid1Process.task,src.machine.pid1.pid1Process.group⟩
    have quiet : Cleanup.Pid1SignalsQuiet c.kernel := by
      rw [fields]; exact ⟨src.machine.pid1.pid1Quiet.task,src.machine.pid1.pid1Quiet.group⟩
    have actions : ProvableZdr.Gate.Proof.Files.defaultActions c.kernel := by rw [fields]; exact src.machine.defaultActions
    rw [Contracts.Wire.pid1_drops_sigpipe cur hit facts quiet actions,Contracts.Wire.ok_bind]
    exact notifiedReturn id 0 row clean
  obtain ⟨_,procs⟩ := src.machine.procs
  have child : t.process ≠ .namespaceInit := fun eq => parent (congrArg ProcessId.leaderTid ((procs.leaders tid t found).symm.trans eq))
  obtain ⟨p,atP⟩ := (KernelFrame.task_resources procs.tasks found (by simp [Task.holdsResources,Task.exitWork,phase])).1
  have group : c.kernel.process? t.process = some p := by rw [fields]; exact atP
  have proc : c.kernel.currentProcess? = some p := by simp [KernelData.currentProcess?,row,group]
  obtain ⟨pt,atPt,init,_⟩ := src.machine.pid1.pid1Process.task
  have peer := Procs.fatal_has_peer (k := c.kernel) (show c.kernel.task? pid1 = some pt by rw [fields]; exact atPt) init child
  unfold Tkill.send
  rw [StateT.run_bind]
  have prep := pipe_signal_prepare (tid := tid) row proc c rfl active
  cases delivery : (SendSignal.prepare tid t Signal.SIGPIPE Signal.SI_USER).run c with
  | error why => rwa [delivery] at prep
  | ok pair =>
    obtain ⟨how,mid⟩ := pair
    rw [delivery] at prep
    have back := prep.kernel
    simp only [Contracts.Wire.ok_bind]
    cases how with
    | dropped v => exact notifiedReturn (c := mid) id v (back ▸ row) (back ▸ clean)
    | queued info =>
      let queued := {t with pendingSignals := t.pendingSignals ++ [info]}
      let next := {mid with kernel := mid.kernel.modifyTask tid fun task => {task with pendingSignals := task.pendingSignals ++ [info]}}
      have here : next.kernel.task? tid = some queued := by
        change (mid.kernel.modifyTask tid _).task? tid = _
        rw [task?_modifyTask,ite_eq_left rfl,show mid.kernel.task? tid = some t from back ▸ hit]; rfl
      have on' : next.kernel.current = some tid := by change mid.kernel.current = _; rw [back]; exact cur
      have atNext : next.kernel.currentTask? = some queued := by simp [KernelData.currentTask?,on',here]
      have vm : VM.NoKvm mid.kernel := back ▸ clean
      exact notifiedReturn (c := next) id 0 atNext ⟨vm.files,vm.vms⟩
    | fatal =>
      let last := {mid with kernel := VM.startGroupExitMembers mid.kernel t.process p (.killed Signal.SIGPIPE false) (mid.kernel.threadsInOrder t.process)}
      have atMid : getCurrentTask.run mid = .ok (t,mid) := by simp [getCurrentTask,StateT.run_bind,back,row]; rfl
      have kill : (SendSignal.killCaller t.process Signal.SIGPIPE).run mid = .ok (.exits,last) :=
        fatal_run_with_peer (ctx := mid) (.killed Signal.SIGPIPE false) (back ▸ group) (back ▸ peer)
          (by simp [ProcessId.requireNotGlobalInit,child])
      have act : (getCurrentTask >>= fun task => SendSignal.killCaller task.process Signal.SIGPIPE).run mid =
          .ok (.exits,last) := by rw [StateT.run_bind,atMid,Contracts.Wire.ok_bind]; exact kill
      change AttemptResult c (((getCurrentTask >>= fun task => SendSignal.killCaller task.process Signal.SIGPIPE).run mid) >>=
        fun pair => (afterSignal id pair.1).run pair.2)
      rw [act,Contracts.Wire.ok_bind]
      trivial

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
