import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadResult
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReblockStep
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A scalar or vector pipe retry returns or sleeps. In both cases restoration
of the previous current task and the checked file release complete. -/
theorem pipe_retry_finish_as {c : Context} {tid caller task entry wait file mid out} {body signal : SysM Outcome}
    (row : c.kernel.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (allowed : out = .blocked → task.signalPending = false)
    (ops : waitOperations tid task entry wait = ⟨.asCurrent body,some signal,true⟩)
    (order : ∀ k : KernelData, wait.releaseOrder k.openFileHeld = [file].filter (fun id => !k.openFileHeld id))
    (ran : body.run {c with kernel := pipeRetryCaller c.kernel tid task entry} = .ok (out,mid))
    (phase : caller.phase = .syscall entry)
    (done_ : PipeReadDone file tid caller entry out mid.kernel) :
    ∃ final, (resumeStep tid).run c = .ok (0,final) ∧ VM.NoKvm final.kernel := by
  have now := done_.cur
  cases out with
  | restores | executes | exits => exact done_.phase.elim
  | returns value =>
    obtain ⟨atMid,ordinary⟩ := done_.phase
    have noRestart : value ≠ Errno.ERESTARTSYS.result := by rintro rfl; cases ordinary
    let parked := {caller with phase := Task.Phase.parked (entry.complete value), restartBlock :=
      if value = Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else caller.restartBlock}
    let after := {mid.kernel.setTask tid parked with current := c.kernel.current}
    obtain ⟨released,events,release,clean⟩ := (done_.files.tables (u := after) rfl rfl).release (order after)
    obtain ⟨fold,rfl⟩ := KernelData.releaseOpenFilesChecked_ok release
    let final := {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs after released}
    refine ⟨final,?_,clean⟩
    change body ⟨pipeRetryCaller c.kernel tid task entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.returns value,mid) at ran
    simp [resumeStep,row,blocked,off,ops,normal,setKernel,setReleased_eq,
        readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,getCurrent,getCurrentTask,modifyCurrentTask,modifyKernel,
        get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,
        MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,
        show ({c.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}) =
          pipeRetryCaller c.kernel tid task entry from rfl,ran,atMid,now,ordinary,noRestart,phase,final] <;> erw [fold] <;> rfl
  | blocked =>
    have quiet := allowed rfl
    obtain ⟨next,atMid⟩ := done_.phase
    let after := {mid.kernel with current := c.kernel.current}
    obtain ⟨released,events,release,clean⟩ := (done_.files.tables (u := after) rfl rfl).release (order after)
    obtain ⟨fold,rfl⟩ := KernelData.releaseOpenFilesChecked_ok release
    let final := {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs after released}
    refine ⟨final,?_,clean⟩
    change body ⟨pipeRetryCaller c.kernel tid task entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.blocked,mid) at ran
    simp [resumeStep,row,blocked,off,ops,normal,setKernel,setReleased_eq,
        readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,getCurrentTask,quiet,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,
        show ({c.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}) =
          pipeRetryCaller c.kernel tid task entry from rfl,ran,atMid,final] <;> erw [fold] <;> rfl

theorem pipe_retry_finish {c : Context} {tid task entry wait file mid out} {body signal : SysM Outcome}
    (row : c.kernel.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (allowed : out = .blocked → task.signalPending = false)
    (ops : waitOperations tid task entry wait = ⟨.asCurrent body,some signal,true⟩)
    (order : ∀ k : KernelData, wait.releaseOrder k.openFileHeld = [file].filter (fun id => !k.openFileHeld id))
    (ran : body.run {c with kernel := pipeRetryCaller c.kernel tid task entry} = .ok (out,mid))
    (done_ : PipeReadDone file tid {task with phase := .syscall entry} entry out mid.kernel) :
    ∃ final, (resumeStep tid).run c = .ok (0,final) ∧ VM.NoKvm final.kernel :=
  pipe_retry_finish_as row blocked off normal allowed ops order ran rfl done_

end ProvableZdr.Gate.Proof.Extra.KernelStop
