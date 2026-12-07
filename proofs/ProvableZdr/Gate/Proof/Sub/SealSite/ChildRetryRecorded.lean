import ProvableZdr.Gate.Proof.Sub.SealSite.ChildRetryInterrupt
import ProvableZdr.Gate.Proof.Machine.Extra.PipeExitFinish
import ProvableZdr.Gate.Proof.Machine.Extra.PipeRetryFinish
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude LinuxUser.Syscalls Extra Extra.ChildTrack
open Sub.ChildExecPath KernelFrame ReporterStep Extra.KernelStop

theorem recordedRetry {c : Context} {tid caller task entry wait file mid out} {body signal : SysM Outcome}
    (row : c.kernel.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (allowed : out = .blocked → task.signalPending = false)
    (ops : waitOperations tid task entry wait = ⟨.asCurrent body,some signal,true⟩)
    (order : ∀ k : KernelData, wait.releaseOrder k.openFileHeld = [file].filter (fun id => !k.openFileHeld id))
    (ran : body.run {c with kernel := pipeRetryCaller c.kernel tid task entry} = .ok (out,mid))
    (phase : caller.phase = .syscall entry)
    (spaces : mid.kernel.spaces = c.kernel.spaces) (fs : mid.kernel.fileSystem = c.kernel.fileSystem)
    (back : mid.kernel.backing = c.kernel.backing) (vsock : OnlyVsockSockets mid.kernel)
    (sid : ∀ b, mid.kernel.task? tid = some b → b.space = task.space)
    (done_ : PipeReadDone file tid caller entry out mid.kernel) :
    ∃ final, (resumeStep tid).run c = .ok (0,final) ∧ VM.NoKvm final.kernel ∧ RawRetry c.kernel final.kernel tid task entry := by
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
    refine ⟨final,?_,clean,?_⟩
    rotate_left
    · have storage := releaseTables (done_.files.tables (u := after) rfl rfl).clean (show OnlyVsockSockets after from vsock) release
      have atCaller : mid.kernel.task? tid = some caller := by simpa only [KernelData.currentTask?,now,Option.bind_some] using atMid
      have atParked : released.task? tid = some parked := by
        simp only [KernelData.task?,storage.tasks]
        change (mid.kernel.setTask tid parked).task? tid = some parked
        simp [task?_setTask]
      exact .inr ⟨storage.spaces.trans spaces,storage.fs.trans fs,storage.backing.trans back,
        parked,atParked,sid caller atCaller,.inl ⟨value,rfl⟩⟩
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
    refine ⟨final,?_,clean,?_⟩
    rotate_left
    · have storage := releaseTables (done_.files.tables (u := after) rfl rfl).clean (show OnlyVsockSockets after from vsock) release
      let parked := {caller with phase := Task.Phase.blocked entry next}
      have before : mid.kernel.task? tid = some parked := by simpa only [KernelData.currentTask?,now,Option.bind_some] using atMid
      have atBlocked : released.task? tid = some parked := by simpa only [KernelData.task?,storage.tasks] using before
      exact .inr ⟨storage.spaces.trans spaces,storage.fs.trans fs,storage.backing.trans back,
        parked,atBlocked,sid parked before,.inr (.inl ⟨next,rfl⟩)⟩
    change body ⟨pipeRetryCaller c.kernel tid task entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.blocked,mid) at ran
    simp [resumeStep,row,blocked,off,ops,normal,setKernel,readIfNext,peekAnswer?,setReleased_eq,
        getCurrentTask,quiet,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,
        show ({c.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}) =
          pipeRetryCaller c.kernel tid task entry from rfl,ran,atMid,final] <;> erw [fold] <;> rfl

theorem exitedRetry {c mid : Context} {tid t entry wait file bs n done}
    (found : c.kernel.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (kind : PipeWriter file wait bs n done)
    (ran : (Pipe.resumeWrite file bs n done).run {c with kernel := pipeRetryCaller c.kernel tid t entry} = .ok (.exits,mid))
    (files : PipeFiles file mid.kernel) (vsock : OnlyVsockSockets mid.kernel) (exitRow : (mid.kernel.task? tid).any (·.exitWork.isNone) = false) :
    ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel ∧ RawRetry c.kernel last.kernel tid t entry := by
  let selected := c.kernel.current.filter fun old => (mid.kernel.task? old).any (·.exitWork.isNone)
  let after := {mid.kernel with current := selected}
  have order : wait.releaseOrder after.openFileHeld = [file].filter (fun id => !after.openFileHeld id) := by cases kind <;> rfl
  obtain ⟨released,events,release,clean⟩ := (files.tables (u := after) rfl rfl).release order
  obtain ⟨fold,-⟩ := KernelData.releaseOpenFilesChecked_ok release
  let last :=
    {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs mid.kernel released}
  refine ⟨last,?_,clean,?_⟩
  rotate_left
  · have storage := releaseTables (files.tables (u := after) rfl rfl).clean (show OnlyVsockSockets after from vsock) release
    left
    intro q hit
    change released.task? tid = some q at hit
    have seen : mid.kernel.task? tid = some q := by simpa only [KernelData.task?,storage.tasks] using hit
    rw [seen,Option.any_some] at exitRow
    cases ph : q.phase <;> simp [Task.exitWork,ph] at exitRow
    exact ⟨_,rfl⟩
  change Pipe.resumeWrite file bs n done ⟨pipeRetryCaller c.kernel tid t entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
    .ok (.exits,mid) at ran
  cases kind <;>
    simp [resumeStep,found,blocked,off,normal,waitOperations,readIfNext,peekAnswer?,setKernel,setReleased_eq,
      get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,liftM,MonadLiftT.monadLift,MonadLift.monadLift,
      StateT.lift,show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) =
        pipeRetryCaller c.kernel tid t entry from rfl,ran,exitRow,last] <;> erw [fold] <;> rfl


end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
