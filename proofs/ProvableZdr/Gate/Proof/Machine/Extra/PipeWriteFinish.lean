import ProvableZdr.Gate.Proof.Machine.Extra.PipeWritePass

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "NotifyReaders" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "NotifyAfter" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

private structure Active (file : OpenFileId) (tid : Tid) (task : Task) (k : KernelData) : Prop where
  files : PipeFiles file k
  current : k.current = some tid
  row : k.currentTask? = some task

private def Completes (file : OpenFileId) (tid : Tid) (task : Task) (entry : SyscallEntry) (op : SysM Outcome) : Prop :=
  ∀ c, Active file tid task c.kernel → ∃ out last, op.run c = .ok (out,last) ∧ PipeReadDone file tid task entry out last.kernel

private theorem emitReturn {file tid t entry} (v : BitVec 64) (ordinary : Errno.restartCode? v = none) :
    Completes file tid t entry (pure (.returns v)) := by
  intro c active
  exact ⟨_,c,rfl,active.files,active.current,active.row,ordinary⟩

private theorem sleep {file tid t entry} (phase : t.phase = .syscall entry) (wait : Wait) :
    Completes file tid t entry (block wait) := by
  intro c active
  let last := {c with kernel := c.kernel.setTask tid {t with phase := .blocked entry wait}}
  refine ⟨.blocked,last,?_,active.files.tables rfl rfl,active.current,wait,?_⟩
  · simp [last,block,getCurrentTask,getSyscallEntry,getCurrent,modifyCurrentTask,modifyKernel,
      active.current,active.row,phase,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
      pure,StateT.pure,StateT.run,Except.bind,Except.pure]
    rfl
  · change (last.kernel.current.bind last.kernel.task?) = _
    change (c.kernel.current.bind last.kernel.task?) = _
    simp [active.current,last,task?_setTask]

private theorem afterAction {file tid t entry} {op : SysM Unit} {tail : Unit → SysM Outcome}
    (act : ∀ c, Active file tid t c.kernel → ∃ last, op.run c = .ok ((),last) ∧ Active file tid t last.kernel)
    (rest : Completes file tid t entry (tail ())) : Completes file tid t entry (op >>= tail) := by
  intro c ready
  obtain ⟨mid,step,ready'⟩ := act c ready
  obtain ⟨out,last,done_,good⟩ := rest mid ready'
  exact ⟨out,last,by rw [StateT.run_bind,step,Contracts.Wire.ok_bind]; exact done_,good⟩

private theorem store (file tid t id pipe) (c : Context) (ready : Active file tid t c.kernel) :
    ∃ last, (SetPipe id pipe).run c = .ok ((),last) ∧ Active file tid t last.kernel :=
  ⟨_,rfl,ready.files.tables rfl rfl,ready.current,ready.row⟩

private theorem readers (file tid t id) (c : Context) (ready : Active file tid t c.kernel) :
    ∃ last, (NotifyReaders id).run c = .ok ((),last) ∧ Active file tid t last.kernel :=
  ⟨_,rfl,ready.files.mapEpolls _,ready.current,ready.row⟩

private theorem notify_run (c : Context) (id : PipeId) :
  let woke := c.kernel.notifyPipeReaders id (Poll.readableMask.setWidth 32)
  (NotifyAfter id false).run c =
      (if (woke.pipe? id).any (!·.isFull) then
        Except.ok ((),{c with kernel := woke.notifyPipeWriters id (Poll.writableMask.setWidth 32)})
      else Except.ok ((),{c with kernel := woke})) := by
  intro woke
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  change ((if (woke.pipe? id).any (!·.isFull) then
      (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id else pure ()).run {c with kernel := woke}) = _
  split <;> rfl

private theorem notify (file tid t id) (c : Context) (ready : Active file tid t c.kernel) :
    ∃ last, (NotifyAfter id false).run c = .ok ((),last) ∧ Active file tid t last.kernel := by
  let woke := c.kernel.notifyPipeReaders id (Poll.readableMask.setWidth 32)
  have act : Active file tid t woke := ⟨ready.files.mapEpolls _,ready.current,ready.row⟩
  rw [notify_run]
  split
  · exact ⟨_,rfl,act.files.mapEpolls _,act.current,act.row⟩
  · exact ⟨_,rfl,act⟩

/-- Waking readers and writers after a fatal SIGPIPE keeps the exit row and
allows the outer retry to release the file it used to hold. -/
theorem pipe_write_broken_exit {c : Context} {file tid} (id : PipeId) (files : PipeFiles file c.kernel)
    (exitRow : (c.kernel.task? tid).any (·.exitWork.isNone) = false) :
    ∃ last, ((NotifyAfter id false) >>= fun _ => pure Outcome.exits).run c = .ok (.exits,last) ∧
      PipeFiles file last.kernel ∧ (last.kernel.task? tid).any (·.exitWork.isNone) = false := by
  rw [StateT.run_bind,notify_run]
  split
  · exact ⟨_,rfl,(files.mapEpolls _).mapEpolls _,exitRow⟩
  · exact ⟨_,rfl,files.mapEpolls _,exitRow⟩

private theorem afterTask {file tid t entry} {f : Task → SysM Outcome} (rest : Completes file tid t entry (f t)) :
    Completes file tid t entry (getCurrentTask >>= f) := by
  intro c ready
  obtain ⟨out,last,ran,ok⟩ := rest c ready
  refine ⟨out,last,?_,ok⟩
  have row : getCurrentTask.run c = .ok (t,c) := by
    simp [getCurrentTask,StateT.run_bind,StateT.run_get,ready.row,StateT.run_pure]; rfl
  rw [StateT.run_bind,row,Contracts.Wire.ok_bind]
  exact ran

/-- A write to a pipe without a reader wakes waiters after handling SIGPIPE.
With its caller still installed, the remaining result is EPIPE or a partial count. -/
theorem pipe_write_broken_return {c : Context} {file tid t entry} (id : PipeId) (written : Nat)
    (files : PipeFiles file c.kernel) (current : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (bound : written ≤ Files.maxRwCount) :
    ∃ out last, ((NotifyAfter id false) >>= fun _ => pure (.returns (WriteResult written .EPIPE))).run c = .ok (out,last) ∧
      PipeReadDone file tid t entry out last.kernel := by
  apply afterAction (notify file tid t id) _ c ⟨files,current,row⟩
  apply emitReturn
  change Errno.restartCode? (if written == 0 then Errno.EPIPE.result else BitVec.ofNat 64 written) = none
  split
  · decide
  · apply VM.restartCode?_eq_none_of_lt
    change written ≤ 0x7ffff000 at bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

/-- Publishing a write pass on a live pipe either returns an ordinary value or
blocks the issuing task. Reader and writer wakeups keep the selected task and file. -/
theorem pipe_write_finish {c : Context} {file tid t entry} (id wasEmpty count written) (acc : PipeWriteAcc)
    (files : PipeFiles file c.kernel) (current : c.kernel.current = some tid) (task : c.kernel.currentTask? = some t)
    (phase : t.phase = .syscall entry) (bound : written + acc.2.2.1 ≤ Files.maxRwCount)
    (errors : ∀ e, acc.2.2.2 = some e → e = .ENOMEM ∨ e = .EFAULT) :
    ∃ out last, (finishPipeWrite file id wasEmpty count written acc).run c = .ok (out,last) ∧
      PipeReadDone file tid t entry out last.kernel := by
  obtain ⟨bs,pipe,placed,stopped⟩ := acc
  have ordinary : Errno.restartCode? (BitVec.ofNat 64 (written+placed)) = none := by
    apply VM.restartCode?_eq_none_of_lt
    change written + placed ≤ 0x7ffff000 at bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  suffices all : Completes file tid t entry (finishPipeWrite file id wasEmpty count written (bs,pipe,placed,stopped)) from
    all c ⟨files,current,task⟩
  unfold finishPipeWrite
  dsimp only
  apply afterAction (store file tid t id pipe)
  cases stopped with
  | some e =>
    apply afterAction (notify file tid t id)
    apply emitReturn
    change Errno.restartCode? (if written+placed == 0 then e.result else BitVec.ofNat 64 (written+placed)) = none
    split
    · rcases errors e rfl with rfl | rfl <;> decide
    · exact ordinary
  | none =>
    repeat' (try dsimp only) <;> first
      | with_reducible apply emitReturn _ ordinary
      | with_reducible apply sleep phase
      | with_reducible apply afterAction (notify file tid t id)
      | with_reducible apply afterAction (readers file tid t id)
      | with_reducible apply afterTask
      | split

end ProvableZdr.Gate.Proof.Extra.KernelStop
