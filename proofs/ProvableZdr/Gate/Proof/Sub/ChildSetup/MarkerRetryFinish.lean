import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetryResources
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude LinuxUser.Syscalls Extra Extra.ChildTrack
open KernelFrame Extra.KernelStop SealSite.ChildGate

/-- After the driver records the value, the descriptor pins its OFD.
The retry computation follows ChildGate.recordedRetry. -/
theorem recorded {c : Context} {tid caller task entry wait file mid out} {body signal : SysM Outcome}
    (row : c.kernel.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (allowed : out = .blocked → task.signalPending = false)
    (ops : waitOperations tid task entry wait = ⟨.asCurrent body,some signal,true⟩)
    (order : ∀ k : KernelData, wait.releaseOrder k.openFileHeld = [file].filter (fun id => !k.openFileHeld id))
    (ran : body.run {c with kernel := pipeRetryCaller c.kernel tid task entry} = .ok (out,mid))
    (phase : caller.phase = .syscall entry)
    (slot : Slotted c.kernel file)
    (resources : out ≠ .exits → MarkerResources c.kernel mid.kernel)
    (exactWait : out = .blocked → ∃ who b e, mid.kernel.current = some who ∧ mid.kernel.task? who = some b ∧
      b.phase = .blocked e wait)
    (spaces : mid.kernel.spaces = c.kernel.spaces)
    (back : mid.kernel.backing = c.kernel.backing)
    (sid : ∀ b, mid.kernel.task? tid = some b → b.space = task.space)
    (done_ : PipeReadDone file tid caller entry out mid.kernel) :
    ∃ final, (resumeStep tid).run c = .ok (0,final) ∧ VM.NoKvm final.kernel ∧ Post c.kernel final.kernel tid task entry wait := by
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
    · have atCaller : mid.kernel.task? tid = some caller := by simpa only [KernelData.currentTask?,now,Option.bind_some] using atMid
      have post := resources (by intro impossible; cases impossible)
      have parkedRows : MarkerResources c.kernel after :=
        (post.trans (MarkerResources.setTask atCaller parked rfl)).trans (current _ _)
      have eq := release_eq (slot.transfer parkedRows.tables) (order after) release
      have hit : after.task? tid = some parked := by change (mid.kernel.setTask tid parked).task? tid = _; simp [task?_setTask]
      change Post c.kernel released tid task entry wait
      rw [eq]
      exact .inr ⟨parkedRows,spaces,back,parked,hit,sid caller atCaller,.inl ⟨value,rfl⟩⟩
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
    · let parked := {caller with phase := Task.Phase.blocked entry next}
      have before : mid.kernel.task? tid = some parked := by simpa only [KernelData.currentTask?,now,Option.bind_some] using atMid
      have post := (resources (by intro impossible; cases impossible)).trans (current mid.kernel c.kernel.current)
      have eq := release_eq (slot.transfer post.tables) (order after) release
      obtain ⟨who,b,e,selected,found,reblocked⟩ := exactWait rfl
      cases Option.some.inj (now.symm.trans selected)
      cases Option.some.inj (before.symm.trans found)
      change Post c.kernel released tid task entry wait
      rw [eq]
      exact .inr ⟨post,spaces,back,parked,before,sid parked before,.inr (.inl
        (congrArg (Task.Phase.blocked entry) (Task.Phase.blocked.inj reblocked).2))⟩
    change body ⟨pipeRetryCaller c.kernel tid task entry,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.blocked,mid) at ran
    simp [resumeStep,row,blocked,off,ops,normal,setKernel,readIfNext,peekAnswer?,setReleased_eq,
        getCurrentTask,quiet,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,
        show ({c.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}) =
          pipeRetryCaller c.kernel tid task entry from rfl,ran,atMid,final] <;> erw [fold] <;> rfl

/-- A fatal retry stages exit before restoring the previous selection and releasing its wait.
The trace follows ChildGate.exitedRetry. -/
theorem exited {c mid : Context} {tid t entry wait file bs n done}
    (found : c.kernel.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (kind : PipeWriter file wait bs n done)
    (ran : (Pipe.resumeWrite file bs n done).run {c with kernel := pipeRetryCaller c.kernel tid t entry} = .ok (.exits,mid))
    (files : PipeFiles file mid.kernel) (vsock : OnlyVsockSockets mid.kernel) (exitRow : (mid.kernel.task? tid).any (·.exitWork.isNone) = false) :
    ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel ∧ Post c.kernel last.kernel tid t entry wait := by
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


end ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
