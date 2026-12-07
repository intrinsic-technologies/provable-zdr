import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFatal

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false
local notation "NotifyAfter" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

inductive ClosedWrite (file : OpenFileId) (tid : Tid) (entry : SyscallEntry) (k : KernelData) : Outcome → Prop where
  | completed {caller out} : caller.phase = .syscall entry → PipeReadDone file tid caller entry out k → ClosedWrite file tid entry k out
  | died : PipeFiles file k → (k.task? tid).any (·.exitWork.isNone) = false → ClosedWrite file tid entry k .exits

/-- A child that writes after the last reader closes can drop SIGPIPE, queue it,
or enter group exit. All three retain enough file state for the outer resume. -/
theorem pipe_write_closed_child {c : Context} {file opened id pipe bs n written tid t entry p}
    (growth : c.failedGrowths ≠ none) (files : PipeFiles file c.kernel)
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some pipe) (closed : c.kernel.pipeHasReader id = false)
    (current : c.kernel.current = some tid) (atTid : c.kernel.task? tid = some t)
    (phase : t.phase = .syscall entry) (group : c.kernel.process? t.process = some p)
    (child : t.process ≠ .namespaceInit) (peer : (c.kernel.threadsInOrder t.process).length ≠ c.kernel.tasks.size)
    (solo : c.kernel.threadsInOrder t.process = [(tid,t)]) (bound : written ≤ Files.maxRwCount) :
    match (Pipe.resumeWrite file bs n written).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (out,last) => ClosedWrite file tid entry last.kernel out := by
  have row : c.kernel.currentTask? = some t := by simp [KernelData.currentTask?,current,atTid]
  have atProc : c.kernel.currentProcess? = some p := by simp [KernelData.currentProcess?,row,group]
  rw [pipe_closed_run fileRow target live closed current row,StateT.run_bind]
  unfold Tkill.send
  rw [StateT.run_bind]
  have safe := pipe_signal_prepare (tid := tid) row atProc c rfl growth
  cases prepared : (SendSignal.prepare tid t Signal.SIGPIPE Signal.SI_USER).run c with
  | error why => simpa only [prepared,Bind.bind,Except.bind] using safe
  | ok pair =>
    obtain ⟨delivery,mid⟩ := pair
    rw [prepared] at safe
    have back := safe.kernel
    have ordinary {caller : Task} (src : Context) (phase : caller.phase = .syscall entry) (ret : BitVec 64)
        (keep : PipeFiles file src.kernel) (on : src.kernel.current = some tid) (seen : src.kernel.currentTask? = some caller) :
        ∃ out last, (afterPipeSigpipe id written (.returns ret)).run src = .ok (out,last) ∧ ClosedWrite file tid entry last.kernel out := by
      obtain ⟨out,last,ok,done_⟩ := pipe_write_broken_return (entry := entry) id written keep on seen bound
      exact ⟨out,last,ok,.completed phase done_⟩
    dsimp only [Bind.bind,Except.bind]
    cases delivery with
    | dropped ret =>
      obtain ⟨out,last,ok,done_⟩ := ordinary mid phase ret (back ▸ files) (back ▸ current) (back ▸ row)
      change (match (afterPipeSigpipe id written (.returns ret)).run mid with | .error why => _ | .ok (o,l) => _)
      rw [ok]; exact done_
    | queued info =>
      let queued := {t with pendingSignals := t.pendingSignals ++ [info]}
      let next := {mid with kernel := mid.kernel.modifyTask tid fun task => {task with pendingSignals := task.pendingSignals ++ [info]}}
      have here : next.kernel.task? tid = some queued := by
        change (mid.kernel.modifyTask tid _).task? tid = _
        rw [task?_modifyTask,ite_eq_left rfl,show mid.kernel.task? tid = some t from back ▸ atTid]; rfl
      have on : next.kernel.current = some tid := by change mid.kernel.current = _; rw [back]; exact current
      have seen : next.kernel.currentTask? = some queued := by
        simp only [KernelData.currentTask?,on,Option.bind_some,here]
      have keep := (show PipeFiles file mid.kernel from back ▸ files).tables (u := next.kernel) rfl rfl
      obtain ⟨out,last,ok,done_⟩ := ordinary next (show queued.phase = .syscall entry from phase) 0 keep on seen
      change (match (afterPipeSigpipe id written (.returns 0)).run next with | .error why => _ | .ok (o,l) => _)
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
      obtain ⟨last,wake,keep,finished⟩ := pipe_write_broken_exit (c := failed) id saved.1 saved.2
      let body : SysM Outcome := getCurrentTask >>= fun task => SendSignal.killCaller task.process Signal.SIGPIPE
      have actual : body.run mid = .ok (.exits,failed) := by
        unfold body
        rw [StateT.run_bind,cur,Contracts.Wire.ok_bind]
        exact kill'
      change (match (body.run mid >>= fun pair => (afterPipeSigpipe id written pair.1).run pair.2) with
        | .error why => ReadStop c.kernel c why | .ok (out,last) => ClosedWrite file tid entry last.kernel out)
      rw [actual,Contracts.Wire.ok_bind]
      change (match (afterPipeSigpipe id written .exits).run failed with | .error why => _ | .ok (o,l) => _)
      change (afterPipeSigpipe id written .exits).run failed = _ at wake
      rw [wake]; exact .died keep finished

end ProvableZdr.Gate.Proof.Extra.KernelStop
