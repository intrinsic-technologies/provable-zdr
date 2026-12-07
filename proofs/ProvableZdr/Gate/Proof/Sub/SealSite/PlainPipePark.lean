import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeRetained
import ProvableZdr.Gate.Proof.Machine.Extra.PipeRetryFinish

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Extra.KernelStop

/-- The read's native result becomes the parked caller's RAX, or stays absent on
a reblock. Its retained descriptor makes the final release empty. -/
theorem pipeRetry_park {ctx mid : Context} {task entry file addr len out}
    (found : ctx.kernel.task? pid1 = some task) (phase : task.phase = .blocked entry (.pipeRead file addr len))
    (off : ctx.kernel.current ≠ some pid1) (quiet : task.signalPending = false)
    (normal : ctx.answers.head? ≠ some Answer.interrupt)
    (held : ∀ k : KernelData, k.fileTables = mid.kernel.fileTables → k.openFileHeld file = true)
    (ran : (Pipe.resumeRead file [⟨addr.toNat,len⟩] len).run
      {ctx with kernel := pipeRetryCaller ctx.kernel pid1 task entry} = .ok (out,mid))
    (done_ : PipeReadDone file pid1 {task with phase := .syscall entry} entry out mid.kernel) :
    ∃ last, (resumeStep pid1).run ctx = .ok (0,last) ∧ VM.NoKvm last.kernel ∧
      last.kernel.pipes = mid.kernel.pipes ∧ (∀ a, gateByteData last.kernel a = gateByteData mid.kernel a) ∧
      ∀ s : KernelState, (Attempt.callValue {s with external := last.kernel} pid1).map BitVec.toInt = readResult out := by
  let wait := Wait.pipeRead file addr len
  let body := Pipe.resumeRead file [⟨addr.toNat,len⟩] len
  have ops : waitOperations pid1 task entry wait = ⟨.asCurrent body,some (Pipe.interruptRead file),true⟩ := rfl
  have order (k : KernelData) (same : k.fileTables = mid.kernel.fileTables) : wait.releaseOrder k.openFileHeld = [] := by
    change [file].filter (fun f => !k.openFileHeld f) = []
    simp [held k same]
  have cur := done_.cur
  let caller := {task with phase := Task.Phase.syscall entry}
  have activated : ({ctx.kernel with current := some pid1}.setTask pid1 caller) =
      pipeRetryCaller ctx.kernel pid1 task entry := rfl
  cases out with
  | executes | restores | exits => exact done_.phase.elim
  | returns value =>
    obtain ⟨atMid,ordinary⟩ := done_.phase
    have callerAt : mid.kernel.task? pid1 = some caller := by
      simpa only [KernelData.currentTask?,cur,Option.bind_some] using atMid

    let parked := {caller with phase := Task.Phase.parked (entry.complete value), restartBlock :=
      if value = Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else caller.restartBlock}
    let k := {mid.kernel.setTask pid1 parked with current := ctx.kernel.current}
    let last := {mid with kernel := k, events := mid.events ++ []}
    have release : (wait.releaseOrder k.openFileHeld).foldlM
        (fun current file => current.releaseOpenFileChecked file) k = .ok k := by rw [order k rfl]; rfl
    refine ⟨last,?_,⟨done_.files.clean.files,done_.files.clean.vms⟩,rfl,?_,?_⟩
    · change body ⟨pipeRetryCaller ctx.kernel pid1 task entry,ctx.answers,ctx.events,ctx.failedGrowths,ctx.cpu⟩ =
        .ok (.returns value,mid) at ran
      change task.phase = .blocked entry wait at phase
      simp [resumeStep,found,phase,off,ops,normal,setKernel,readIfNext,peekAnswer?,getCurrent,getCurrentTask,
        modifyCurrentTask,modifyKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,
        MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,activated,caller,ran,atMid,cur,ordinary,
        last,parked,k] <;> erw [release] <;>
        simp [k,parked,caller,setReleased_eq,KernelData.releaseOutputs_of_sockets,modify,modifyGet,
          MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,bind,StateT.bind,Except.bind,Except.pure]
    · intro a
      have atLast : last.kernel.task? pid1 = some parked := by
        change (mid.kernel.setTask pid1 parked).task? pid1 = _; simp [task?_setTask]
      simp only [gateByteData,atLast,callerAt,Option.bind_eq_bind,Option.bind_some]; rfl
    · intro s
      have atLast : last.kernel.task? pid1 = some parked := by
        change (mid.kernel.setTask pid1 parked).task? pid1 = _; simp [task?_setTask]
      simp only [Attempt.callValue,atLast,Option.bind_eq_bind,Option.bind_some,parked,Option.pure_def,
        Option.map_some,Attempt.complete_rax,readResult]
  | blocked =>
    obtain ⟨reason,atMid⟩ := done_.phase
    let k := {mid.kernel with current := ctx.kernel.current}
    let last := {mid with kernel := k, events := mid.events ++ []}
    have release : (wait.releaseOrder k.openFileHeld).foldlM
        (fun current file => current.releaseOpenFileChecked file) k = .ok k := by rw [order k rfl]; rfl
    refine ⟨last,?_,⟨done_.files.clean.files,done_.files.clean.vms⟩,rfl,fun _ => rfl,?_⟩
    · change body ⟨pipeRetryCaller ctx.kernel pid1 task entry,ctx.answers,ctx.events,ctx.failedGrowths,ctx.cpu⟩ =
        .ok (.blocked,mid) at ran
      change task.phase = .blocked entry wait at phase
      simp [resumeStep,found,phase,off,ops,normal,setKernel,readIfNext,peekAnswer?,getCurrentTask,quiet,
        get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
        StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,activated,caller,ran,atMid,last,k] <;> erw [release] <;>
        simp [k,setReleased_eq,KernelData.releaseOutputs_of_sockets,modify,modifyGet,MonadStateOf.modifyGet,
          StateT.modifyGet,pure,StateT.pure,bind,StateT.bind,Except.bind,Except.pure]
    · intro s
      have atLast : last.kernel.task? pid1 = some {caller with phase := .blocked entry reason} := by
        change mid.kernel.task? pid1 = some {{task with phase := Task.Phase.syscall entry} with phase := .blocked entry reason}
        simpa only [KernelData.currentTask?,cur,Option.bind_some] using atMid
      simp only [Attempt.callValue,atLast,Option.bind_eq_bind,Option.bind_some,Option.map_none,readResult]

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
