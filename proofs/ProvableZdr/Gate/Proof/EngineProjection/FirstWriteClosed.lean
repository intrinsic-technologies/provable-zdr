import ProvableZdr.Gate.Proof.EngineProjection.WritePacket
import ProvableZdr.Gate.Proof.Sub.KfChild.CalmWalk

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
local notation "NotifyAfter" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite

private def afterSignal (id : PipeId) (out : Outcome) : SysM Outcome := do
  NotifyAfter id true
  if out matches .exits then return .exits
  return .returns Errno.EPIPE.result

private theorem closed_run {c : Context} {file opened id pipe tid t} (bs : List UserBuffer) (n : Nat)
    (live : c.kernel.pipe? id = some pipe) (closed : c.kernel.pipeHasReader id = false)
    (current : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t) :
    (WritePass file opened id bs n 0 true).run c =
      (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER >>= afterSignal id).run c := by
  have on : getCurrent.run c = .ok (tid,c) := by simp [getCurrent,StateT.run_bind,current]; rfl
  have task : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,StateT.run_bind,row]; rfl
  rw [Contracts.Reply.pipe_write_pass_def,StateT.run_bind,pipe_lookup_run live,Contracts.Wire.ok_bind]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,closed,Bool.not_false,ite_true,on,task,Contracts.Wire.ok_bind]
  rfl

/-- SIGPIPE on an initial write can be dropped, queued while blocked, or start a staged group exit. -/
theorem closed {c : Context} {file opened id pipe bs n tid t entry p}
    (growth : c.failedGrowths ≠ none) (files : PipeFiles file c.kernel)
    (live : c.kernel.pipe? id = some pipe) (noReader : c.kernel.pipeHasReader id = false)
    (current : c.kernel.current = some tid) (atTid : c.kernel.task? tid = some t)
    (phase : t.phase = .syscall entry) (group : c.kernel.process? t.process = some p)
    (child : t.process ≠ .namespaceInit) (peer : (c.kernel.threadsInOrder t.process).length ≠ c.kernel.tasks.size)
    (solo : c.kernel.threadsInOrder t.process = [(tid,t)]) (ready : ProvableZdr.Gate.Proof.Files.DeliveryReady c.kernel)
    (quiet : t.signalPending = false) (refresh : t.rseqNotify = false) :
    match (WritePass file opened id bs n 0 true).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (out,last) => WriteResult tid entry out last.kernel := by
  have row : c.kernel.currentTask? = some t := by simp [KernelData.currentTask?,current,atTid]
  have atProc : c.kernel.currentProcess? = some p := by simp [KernelData.currentProcess?,row,group]
  rw [closed_run bs n live noReader current row,StateT.run_bind]
  unfold Tkill.send
  rw [StateT.run_bind]
  have safe := pipe_signal_prepare (tid := tid) row atProc c rfl growth
  cases prepared : (SendSignal.prepare tid t Signal.SIGPIPE Signal.SI_USER).run c with
  | error why => simpa only [prepared,Bind.bind,Except.bind] using safe
  | ok pair =>
    obtain ⟨delivery,mid⟩ := pair
    rw [prepared] at safe
    have back := safe.kernel
    have ordinary {caller : Task} (src : Context) (ph : caller.phase = .syscall entry)
        (calm : caller.signalPending = false) (fresh : caller.rseqNotify = false) (ret : BitVec 64)
        (keep : PipeFiles file src.kernel) (on : src.kernel.current = some tid) (seen : src.kernel.currentTask? = some caller) :
        ∃ out last, (afterSignal id (.returns ret)).run src = .ok (out,last) ∧ WriteResult tid entry out last.kernel :=
      ⟨_,_,rfl,.ret (k := src.kernel.notifyPipeReaders id (Poll.readableMask.setWidth 32)) on seen ph calm fresh (keep.mapEpolls _).clean _ rfl⟩
    dsimp only [Bind.bind,Except.bind]
    cases delivery with
    | dropped ret =>
      obtain ⟨out,last,ok,done_⟩ := ordinary mid phase quiet refresh ret (back ▸ files) (back ▸ current) (back ▸ row)
      change (match (afterSignal id (.returns ret)).run mid with | .error why => ReadStop c.kernel c why | .ok (o,l) => WriteResult tid entry o l.kernel)
      rw [ok]; exact done_
    | queued info =>
      let queued := {t with pendingSignals := t.pendingSignals ++ [info]}
      let next := {mid with kernel := mid.kernel.modifyTask tid fun task => {task with pendingSignals := task.pendingSignals ++ [info]}}
      have here : next.kernel.task? tid = some queued := by
        change (mid.kernel.modifyTask tid _).task? tid = _
        rw [task?_modifyTask,ite_eq_left rfl,show mid.kernel.task? tid = some t from back ▸ atTid]; rfl
      have on : next.kernel.current = some tid := by change mid.kernel.current = _; rw [back]; exact current
      have seen : next.kernel.currentTask? = some queued := by simp only [KernelData.currentTask?,on,Option.bind_some,here]
      have keep := (show PipeFiles file mid.kernel from back ▸ files).tables (u := next.kernel) rfl rfl
      have blockedSignal := Sub.KfChild.CalmWalk.prepare_queued_blocked ready current prepared
      have signal := prepare_queued_number prepared
      have calm : queued.signalPending = false := by
        simpa only [queued,Task.signalPending,Task.unblockedSignals,List.filter_append,List.filter_cons,signal,blockedSignal,
          Bool.not_true,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil] using quiet
      obtain ⟨out,last,ok,done_⟩ := ordinary next (show queued.phase = .syscall entry from phase) calm refresh 0 keep on seen
      change (match (afterSignal id (.returns 0)).run next with | .error why => ReadStop c.kernel c why | .ok (o,l) => WriteResult tid entry o l.kernel)
      rw [ok]; exact done_
    | fatal =>
      let fatal := VM.startGroupExitMembers mid.kernel t.process p (.killed Signal.SIGPIPE false) (mid.kernel.threadsInOrder t.process)
      let failed := {mid with kernel := fatal}
      have cur : getCurrentTask.run mid = .ok (t,mid) := by simp [getCurrentTask,StateT.run_bind,back,row]; rfl
      have kill := fatal_run_with_peer (ctx := mid) (.killed Signal.SIGPIPE false) (back ▸ group) (back ▸ peer)
        (by simp [ProcessId.requireNotGlobalInit,child])
      have kill' : (SendSignal.killCaller t.process Signal.SIGPIPE).run mid = .ok (.exits,failed) := kill
      have saved := pipe_writer_fatal (p := p) (show mid.kernel.task? tid = some t from back ▸ atTid) phase
        (back ▸ solo) (show PipeFiles file mid.kernel from back ▸ files) (.killed Signal.SIGPIPE false)
      let body : SysM Outcome := getCurrentTask >>= fun task => SendSignal.killCaller task.process Signal.SIGPIPE
      have actual : body.run mid = .ok (.exits,failed) := by
        unfold body
        rw [StateT.run_bind,cur,Contracts.Wire.ok_bind]
        exact kill'
      change (match (body.run mid >>= fun pair => (afterSignal id pair.1).run pair.2) with
        | .error why => ReadStop c.kernel c why | .ok (out,last) => WriteResult tid entry out last.kernel)
      rw [actual,Contracts.Wire.ok_bind]
      exact .fatal rfl saved.2

end ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
