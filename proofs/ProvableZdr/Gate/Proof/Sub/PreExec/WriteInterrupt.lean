import ProvableZdr.Gate.Proof.Sub.PreExec.WriteFinish
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop ChildExecPath

/-- An accepted interrupt before the first byte preserves the buffer and records ERESTARTSYS. -/
theorem interrupted_write {c : Context} {tid t entry wait file bs count tail opened id pipe}
    (packet : c.answers = .interrupt :: tail) (row : c.kernel.task? tid = some t)
    (blocked : t.phase = .blocked entry wait) (kind : PipeWriter file wait bs count 0) (off : c.kernel.current ≠ some tid)
    (signal : t.signalPending = true) (lookup : c.kernel.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .pipe id) (live : c.kernel.pipe? id = some pipe) (files : PipeFiles file c.kernel) :
    WriteAttempt c.kernel tid entry c := by
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {c.kernel with current := some tid}.setTask tid caller
  let on : Context := {c with kernel := calling, answers := tail}
  let woke := calling.notifyPipeReaders id (Poll.readableMask.setWidth 32)
  have action := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt ProvableZdr.Gate.Proof.Extra.KernelStop.interrupt_body) (c := on) 0 lookup target live
  have zero : (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt ProvableZdr.Gate.Proof.Extra.KernelStop.writeValue) 0 = Errno.ERESTARTSYS.result := rfl
  rw [zero] at action
  have atCall : calling.currentTask? = some caller := by
    change calling.task? tid = some caller
    simp [calling,task?_setTask]
  have seen : woke.currentTask? = some caller := atCall
  have cur : woke.current = some tid := rfl
  have fileFacts : PipeFiles file woke := (files.tables (u := calling) rfl rfl).mapEpolls _
  let value := Errno.ERESTARTSYS.result
  by_cases ready : pipe.isFull && calling.pipeHasReader id
  · have good : Pipe.interruptWrite file 0 ⟨calling,tail,c.events,c.failedGrowths,c.cpu⟩ =
        .ok (.returns value,{on with kernel := woke}) := by
      simpa [on,StateT.run,value,woke,ready] using action
    let phase := match Errno.restartCode? value with
      | some code => Task.Phase.interrupted entry code
      | none => .parked (entry.complete value)
    let finished := {caller with phase, restartBlock :=
      if value = Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else caller.restartBlock}
    let after := {woke.setTask tid finished with current := c.kernel.current}
    obtain ⟨released,events,release,clean⟩ := (fileFacts.tables (u := after) rfl rfl).release (wait := wait) (by cases kind <;> rfl)
    obtain ⟨fold,-⟩ := KernelData.releaseOpenFilesChecked_ok release
    let last : Context :=
      {on with kernel := released, events := c.events ++ KernelData.releaseOutputs woke released}
    have before : WriteResult c.kernel tid entry after := by
      refine .inr ⟨⟨rfl,rfl⟩,?_⟩
      intro b found
      change (woke.setTask tid finished).task? tid = some b at found
      rw [task?_setTask,ite_eq_left rfl] at found
      cases found
      exact MarkerPhase.interrupted .ERESTARTSYS (by decide)
    apply accepted_write (last := last) (value := 0) row ?_ clean
      (before.release (fileFacts.tables rfl rfl) (by cases kind <;> rfl) release)
    cases kind <;> simp [resumeStep,row,blocked,off,waitOperations,packet,signal,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,
      Function.comp_apply,Function.const_apply,readAnswer,set,MonadStateOf.set,StateT.set,
      setKernel,setReleased_eq,getCurrent,getCurrentTask,modifyCurrentTask,modifyKernel,
      get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,liftM,MonadLiftT.monadLift,
      MonadLift.monadLift,StateT.lift,show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,
      good,seen,cur,caller,last,on]
    <;> erw [fold] <;> rfl
  · have bad : Pipe.interruptWrite file 0 ⟨calling,tail,c.events,c.failedGrowths,c.cpu⟩ =
        .error (.input .invalid) := by
      simpa [on,StateT.run,ready] using action
    apply invalid_write row
    cases kind <;> simp [resumeStep,row,blocked,off,waitOperations,packet,signal,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,
      Function.comp_apply,Function.const_apply,readAnswer,set,MonadStateOf.set,StateT.set,
      setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
      show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,bad]

end ProvableZdr.Gate.Proof.Sub.PreExec
