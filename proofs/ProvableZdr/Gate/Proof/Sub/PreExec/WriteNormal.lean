import ProvableZdr.Gate.Proof.Sub.PreExec.WriteFinish
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop ChildExecPath

/-- Record the ordinary return or the next wait and release the retained writer. -/
theorem normal_write {base} {c : Context} {tid caller task entry wait file mid out} {body signal : SysM Outcome}
    (row : c.kernel.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (allowed : out = .blocked → task.signalPending = false)
    (ops : waitOperations tid task entry wait = ⟨.asCurrent body,some signal,true⟩)
    (order : ∀ k : KernelData, wait.releaseOrder k.openFileHeld = [file].filter (fun id => !k.openFileHeld id))
    (ran : body.run {c with kernel := pipeRetryCaller c.kernel tid task entry} = .ok (out,mid))
    (phase : caller.phase = .syscall entry)
    (done_ : PipeReadDone file tid caller entry out mid.kernel) :
    SameMemory base mid.kernel → WriteAttempt base tid entry c := by
  intro mem
  have now := done_.cur
  cases out with
  | restores | executes | exits => exact done_.phase.elim
  | returns value =>
    obtain ⟨atMid,ordinary⟩ := done_.phase
    let parked := {caller with phase := Task.Phase.parked (entry.complete value), restartBlock :=
      if value = Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else caller.restartBlock}
    let after := {mid.kernel.setTask tid parked with current := c.kernel.current}
    obtain ⟨released,events,release,clean⟩ := (done_.files.tables (u := after) rfl rfl).release (order after)
    obtain ⟨fold,-⟩ := KernelData.releaseOpenFilesChecked_ok release
    let final :=
      {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs mid.kernel released}
    have held : PipeFiles file after := done_.files.tables rfl rfl
    have before : WriteResult base tid entry after := by
      refine .inr ⟨⟨mem.spaces,mem.backing⟩,?_⟩
      intro b hit
      change (mid.kernel.setTask tid parked).task? tid = some b at hit
      rw [task?_setTask,if_pos rfl] at hit
      cases hit
      exact .parked value
    apply accepted_write (last := final) (value := 0) row ?_ clean (before.release held (order after) release)
    change body ⟨pipeRetryCaller c.kernel tid task entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.returns value,mid) at ran
    simp [resumeStep,row,blocked,off,ops,normal,setKernel,readIfNext,peekAnswer?,setReleased_eq,
        getCurrent,getCurrentTask,modifyCurrentTask,modifyKernel,
        get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,
        MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,
        show ({c.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}) =
          pipeRetryCaller c.kernel tid task entry from rfl,ran,atMid,now,ordinary,phase,final] <;> erw [fold] <;> rfl
  | blocked =>
    have quiet := allowed rfl
    obtain ⟨next,atMid⟩ := done_.phase
    let after := {mid.kernel with current := c.kernel.current}
    obtain ⟨released,events,release,clean⟩ := (done_.files.tables (u := after) rfl rfl).release (order after)
    obtain ⟨fold,-⟩ := KernelData.releaseOpenFilesChecked_ok release
    let final :=
      {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs mid.kernel released}
    have held : PipeFiles file after := done_.files.tables rfl rfl
    have before : WriteResult base tid entry after := by
      refine .inr ⟨⟨mem.spaces,mem.backing⟩,?_⟩
      intro b hit
      have atTid : mid.kernel.task? tid = some {caller with phase := .blocked entry next} := by
        simpa only [KernelData.currentTask?,now,Option.bind_some] using atMid
      cases Option.some.inj (atTid.symm.trans hit)
      exact .blocked next
    apply accepted_write (last := final) (value := 0) row ?_ clean (before.release held (order after) release)
    change body ⟨pipeRetryCaller c.kernel tid task entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.blocked,mid) at ran
    simp [resumeStep,row,blocked,off,ops,normal,setKernel,readIfNext,peekAnswer?,setReleased_eq,
        getCurrentTask,quiet,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,
        show ({c.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}) =
          pipeRetryCaller c.kernel tid task entry from rfl,ran,atMid,final] <;> erw [fold] <;> rfl

end ProvableZdr.Gate.Proof.Sub.PreExec
