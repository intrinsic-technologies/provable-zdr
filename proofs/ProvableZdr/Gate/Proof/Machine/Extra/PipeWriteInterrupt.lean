import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadFinish

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

open Lean.Parser.Tactic in
local macro "pipe_def " n:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))))

private def writeValue (written : Nat) : BitVec 64 :=
  if written == 0 then Errno.ERESTARTSYS.result else BitVec.ofNat 64 written

private theorem interrupt_body {c : Context} {file opened id pipe} (written : Nat)
    (lookup : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some pipe) :
    (Pipe.interruptWrite file written).run c =
      if pipe.isFull && c.kernel.pipeHasReader id then
        .ok (.returns (writeValue written),
          {c with kernel := c.kernel.notifyPipeReaders id (Poll.readableMask.setWidth 32)})
      else .error (.input .invalid) := by
  unfold Pipe.interruptWrite
  rw [StateT.run_bind,held_pipe_run lookup target]
  dsimp only [bind,Except.bind]
  have fetched : (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id c = .ok (pipe,c) :=
    pipe_lookup_run live
  simp only [StateT.run,StateT.bind,fetched]
  dsimp only [bind,Except.bind]
  pipe_def notifyAfterWrite
  pipe_def notifyReaders
  pipe_def notifyWriters
  pipe_def writeResult
  have keep : (c.kernel.notifyPipeReaders id (Poll.readableMask.setWidth 32)).pipe? id = some pipe := live
  cases full : pipe.isFull <;> cases readers : c.kernel.pipeHasReader id <;>
    simp [full,readers,keep,writeValue,modifyKernel,setKernel,throw,throwThe,MonadExceptOf.throw,
      get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,Except.bind,Except.pure,StateT.lift]

theorem pipe_writer_interrupt_step {c : Context} {tid t entry wait file bs count written tail opened id pipe}
    (packet : c.answers = .interrupt :: tail) (row : c.kernel.task? tid = some t)
    (blocked : t.phase = .blocked entry wait) (kind : PipeWriter file wait bs count written) (off : c.kernel.current ≠ some tid)
    (signal : t.signalPending = true) (lookup : c.kernel.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .pipe id) (live : c.kernel.pipe? id = some pipe) (files : PipeFiles file c.kernel) :
    (resumeStep tid).run c = .error (.input .invalid) ∨
      ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel := by
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {c.kernel with current := some tid}.setTask tid caller
  let on : Context := {c with kernel := calling, answers := tail}
  let woke := calling.notifyPipeReaders id (Poll.readableMask.setWidth 32)
  have action := interrupt_body (c := on) written lookup target live
  have atCall : calling.currentTask? = some caller := by
    change calling.task? tid = some caller
    simp [calling,task?_setTask]
  have seen : woke.currentTask? = some caller := atCall
  have cur : woke.current = some tid := rfl
  have fileFacts : PipeFiles file woke := (files.tables (u := calling) rfl rfl).mapEpolls _
  let value := writeValue written
  by_cases ready : pipe.isFull && calling.pipeHasReader id
  · have good : Pipe.interruptWrite file written ⟨calling,tail,c.events,c.failedGrowths,c.cpu⟩ =
        .ok (.returns value,{on with kernel := woke}) := by
      simpa [on,StateT.run,value,woke,ready] using action
    let phase := match Errno.restartCode? value with
      | some code => Task.Phase.interrupted entry code
      | none => .parked (entry.complete value)
    let finished := {caller with phase, restartBlock :=
      if value = Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else caller.restartBlock}
    let after := {woke.setTask tid finished with current := c.kernel.current}
    obtain ⟨released,events,release,clean⟩ := (fileFacts.tables (u := after) rfl rfl).release (wait := wait) (by cases kind <;> rfl)
    obtain ⟨fold,rfl⟩ := KernelData.releaseOpenFilesChecked_ok release
    let last : Context := {on with kernel := released, events := c.events ++ KernelData.releaseOutputs after released}
    right
    refine ⟨last,?_,clean⟩
    cases kind <;> simp [resumeStep,row,blocked,off,waitOperations,packet,signal,readAnswer,set,MonadStateOf.set,StateT.set,
      readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,
      setKernel,setReleased_eq,getCurrent,getCurrentTask,modifyCurrentTask,modifyKernel,
      get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,liftM,MonadLiftT.monadLift,
      MonadLift.monadLift,StateT.lift,show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,
      good,seen,cur,caller,last,on]
    <;> erw [fold] <;> rfl
  · have bad : Pipe.interruptWrite file written ⟨calling,tail,c.events,c.failedGrowths,c.cpu⟩ =
        .error (.input .invalid) := by
      simpa [on,StateT.run,ready] using action
    left
    cases kind <;> simp [resumeStep,row,blocked,off,waitOperations,packet,signal,readAnswer,set,MonadStateOf.set,StateT.set,
      readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,
      setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
      show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,bad]

end ProvableZdr.Gate.Proof.Extra.KernelStop
