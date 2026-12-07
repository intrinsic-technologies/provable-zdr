import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.Contracts.Wire.WriteResumePost

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Park the completing scalar writer after committing its socket changes. -/
def parkedWriter (k : KernelData) (task : Task) (entry : SyscallEntry) (value : BitVec 64) (sockets : SocketTable) :=
  ({k with sockets} : KernelData).setTask pid1 {task with phase := .parked (entry.complete value)}

private theorem statePure_apply {α : Type} (a : α) (c : Context) :
    (StateT.pure a c : Except Stop (α × Context)) = .ok (a, c) := rfl

/-- The parked write releases its wait reference. A descriptor still
retaining the open file makes that release silent for arbitrary packets,
including an empty event log on errno and a short successful prefix. -/
theorem resume_write_return_body {value : BitVec 64} {k : KernelData} {task entry it sockets answers rest events cpu}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send it))))
    (away : k.current ≠ some pid1) (normal : answers.head? ≠ some Answer.interrupt)
    (finish : Errno.restartCode? value = none) (ordinary : (value == Errno.ERESTART_RESTARTBLOCK.result) = false)
    (retained : DescriptorRetains k it.file)
    (transfer : (Socket.Vsock.resumeTransfer it true false).run ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .ok (.returns value,⟨{resumeKernel k task entry with sockets},rest,events,some [],cpu⟩)) :
    resumeStep pid1 ⟨k,answers,[],some [],cpu⟩ = .ok (0,⟨parkedWriter k task entry value sockets,rest,events,some [],cpu⟩) := by
  have final : ({({resumeKernel k task entry with sockets} : KernelData).setTask pid1
      {task with phase := .parked (entry.complete value)} with current := k.current} : KernelData) =
      parkedWriter k task entry value sockets := by
    change ((({k with sockets} : KernelData).setTask pid1 {task with phase := .syscall entry}).setTask pid1
      {task with phase := .parked (entry.complete value)}) = _
    exact setTask_setTask_of_present (k := {k with sockets}) found _ _
  have running : ({resumeKernel k task entry with sockets} : KernelData).current = some pid1 := rfl
  have active : ({resumeKernel k task entry with sockets} : KernelData).currentTask? =
      some {task with phase := .syscall entry} := by
    change (resumeKernel k task entry).task? pid1 = _
    simp [resumeKernel,task?_setTask]
  have held : (parkedWriter k task entry value sockets).openFileHeld it.file = true := by
    apply DescriptorRetains.held
    exact retained.of_tables rfl
  rw [← final] at held ⊢
  generalize ({resumeKernel k task entry with sockets} : KernelData) = raw at transfer running active held ⊢
  have getTask : getCurrentTask.run (Context.mk raw rest events (some []) cpu) =
      .ok ({task with phase := .syscall entry},⟨raw,rest,events,some [],cpu⟩) := by
    simp [getCurrentTask,StateT.run_bind,active]; rfl
  have op : (waitOperations pid1 task entry (.socket (.vsock (.send it)))).resume =
      .asCurrent (Socket.Vsock.resumeTransfer it true false) := rfl
  have intr : (waitOperations pid1 task entry (.socket (.vsock (.send it)))).interrupt =
      some (Socket.Vsock.resumeTransfer it true true) := rfl
  have release : (Wait.socket (.vsock (.send it))).releaseOrder
      ({raw.setTask pid1 {task with phase := .parked (entry.complete value)} with current := k.current} :
        KernelData).openFileHeld = [] := by
    simp only [Wait.releaseOrder,Wait.references,SocketWait.references,List.filter_cons,held,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,List.filter_nil]
  have outputs : KernelData.releaseOutputs (raw.setTask pid1 {task with phase := .parked (entry.complete value)})
      {raw.setTask pid1 {task with phase := .parked (entry.complete value)} with current := k.current} = [] :=
    KernelData.releaseOutputs_of_sockets rfl
  have plainReturn : value ≠ Errno.ERESTART_RESTARTBLOCK.result := by simpa using ordinary
  change Socket.Vsock.resumeTransfer it true false ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
    .ok (.returns value,⟨raw,rest,events,some [],cpu⟩) at transfer
  simp only [resumeKernel] at transfer
  change getCurrentTask _ = _ at getTask
  have current := beq_eq_false_iff_ne.mpr away
  have plain := bne_iff_ne.mpr normal
  simp [resumeStep,found,blocked,current,op,intr,readIfNext,peekAnswer?,modifyCurrentTask,getCurrent,
    setKernel,modifyKernel,setReleased_eq,liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,
    Except.bind,pure,StateT.pure,Except.pure,get,getThe,MonadStateOf.get,StateT.get,modify,modifyGet,
    MonadStateOf.modifyGet,StateT.modifyGet,normal,plain,transfer,running,getTask,finish,ordinary,plainReturn,
    statePure_apply,release,outputs]

/-- A returning write resume exhausts all remaining answers. Its reported
events and parked task are precisely those of the evaluated transfer. -/
theorem resume_write_return_result {k : KernelData} {task entry it sockets answers rest events cpu value r}
    (noKvm : VM.NoKvm k) (found : k.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.send it)))) (away : k.current ≠ some pid1)
    (normal : answers.head? ≠ some Answer.interrupt) (finish : Errno.restartCode? value = none)
    (ordinary : (value == Errno.ERESTART_RESTARTBLOCK.result) = false) (retained : DescriptorRetains k it.file)
    (transfer : (Socket.Vsock.resumeTransfer it true false).run ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .ok (.returns value,⟨{resumeKernel k task entry with sockets},rest,events,some [],cpu⟩))
    (run : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) :
    rest = [] ∧ r = ⟨.returns 0,parkedWriter k task entry value sockets,events⟩ := by
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  let final : Context := ⟨parkedWriter k task entry value sockets,rest,events,some [],cpu⟩
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have raw : resumeStep pid1 {ctx with failedGrowths := some []} = .ok (0,final) :=
    resume_write_return_body found blocked away normal finish ordinary retained transfer
  have clean : VM.NoKvm final.kernel := ⟨noKvm.files,noKvm.vms⟩
  have released := VM.releaseUnheld_run_of_allKvmReferenced task.space final clean.allKvmReferenced
  have finalTask : final.kernel.task? pid1 = some {task with phase := .parked (entry.complete value)} := by
    simp [final,parkedWriter,task?_setTask]
  have wrapped : body.run {ctx with failedGrowths := some []} = .ok (0,final) := by
    simp [body,withDriverReleaseOnCompletion,StateT.run,get,getThe,MonadStateOf.get,StateT.get,
      bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,ctx,found,raw,finalTask,Driver.releaseUnheld,released]
  have grown := VM.growingStacks_run_ok body ctx final 0 wrapped
  change Syscalls.run k answers (growingStacks body) cpu = .ok r at run
  simp only [Syscalls.run,runOutcome,StateT.run_map,ctx] at grown run
  rw [grown] at run
  cases rest <;> cases run
  exact ⟨rfl,rfl⟩

end ProvableZdr.Gate.Contracts.Wire
