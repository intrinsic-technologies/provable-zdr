import ProvableZdr.Gate.Contracts.Wire.FrameBuffer
import LinuxUserProofs.VM.GrowingStacks
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem wait_holds_file {k : KernelData} {task : Task} {entry : SyscallEntry} {iter : SocketTransfer}
    (found : k.task? pid1 = some task) (phase : task.phase = .blocked entry (.socket (.vsock (.send iter)))) :
    k.openFileHeld iter.file = true := by
  unfold KernelData.openFileHeld KernelData.openFileHeldByDescriptorOrWait
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  right
  exact List.any_eq_true.mpr ⟨(pid1,task),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
    by simp [Task.heldWait,phase,Wait.references,SocketWait.references]⟩

private theorem statePure_apply {α : Type} (a : α) (c : Context) :
    (StateT.pure a c : Except Stop (α × Context)) = .ok (a, c) := rfl

/-- A resumed send that needs more credit leaves the task blocked. Its new
iterator holds the same open file, so restoring the old CPU selection never
releases that file or emits an additional event. -/
theorem resumed_send_block_result {k final : KernelData} {task afterTask : Task} {entry afterEntry : SyscallEntry}
    {iter advanced : SocketTransfer} {events answers rest cpu}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send iter))))
    (off : k.current ≠ some pid1) (quiet : task.signalPending = false)
    (normal : (answers.head? != some Answer.interrupt) = true)
    (transfer : (Syscalls.Socket.Vsock.resumeTransfer iter true false).run
      ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ = .ok (.blocked,⟨final,rest,events,some [],cpu⟩))
    (current : final.current = some pid1) (after : final.task? pid1 = some afterTask)
    (phase : afterTask.phase = .blocked afterEntry (.socket (.vsock (.send advanced))))
    (file : advanced.file = iter.file) :
    Syscalls.run k answers (Syscalls.resume pid1) cpu =
      (if rest = [] then .ok ⟨.returns 0,{final with current := k.current},events⟩ else .error (.input .extra)) := by
  let initial : Context := ⟨k,answers,[],none,cpu⟩
  let out : Context := ⟨{final with current := k.current},rest,events,some [],cpu⟩
  have endFound : ({final with current := k.current} : KernelData).task? pid1 = some afterTask := after
  have held : ({final with current := k.current} : KernelData).openFileHeld iter.file = true :=
    file ▸ wait_holds_file endFound phase
  have order : (Wait.socket (.vsock (.send iter))).releaseOrder
      ({final with current := k.current} : KernelData).openFileHeld = [] := by
    simp only [Wait.releaseOrder,Wait.references,SocketWait.references,List.filter_cons,held,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,List.filter_nil]
  have outputs : KernelData.releaseOutputs final {final with current := k.current} = [] :=
    KernelData.releaseOutputs_of_sockets rfl
  have selected : final.currentTask? = some afterTask := by simp [KernelData.currentTask?,current,after]
  have getTask : getCurrentTask.run ⟨final,rest,events,some [],cpu⟩ = .ok (afterTask,⟨final,rest,events,some [],cpu⟩) := by
    simp [getCurrentTask,StateT.run_bind,selected]; rfl
  have op : (waitOperations pid1 task entry (.socket (.vsock (.send iter)))).resume =
      .asCurrent (Syscalls.Socket.Vsock.resumeTransfer iter true false) := rfl
  have intr : (waitOperations pid1 task entry (.socket (.vsock (.send iter)))).interrupt =
      some (Syscalls.Socket.Vsock.resumeTransfer iter true true) := rfl
  have refuses : (waitOperations pid1 task entry (.socket (.vsock (.send iter)))).refusesBlockedWhileSignalPending =
      true := rfl
  have away : (k.current == some pid1) = false := beq_eq_false_iff_ne.mpr off
  have notIntr : answers.head? ≠ some Answer.interrupt := by simpa using normal
  change (Syscalls.Socket.Vsock.resumeTransfer iter true false) _ = _ at transfer
  simp only [resumeKernel] at transfer
  change getCurrentTask _ = _ at getTask
  have raw : resumeStep pid1 {initial with failedGrowths := some []} = .ok (0,out) := by
    simp [initial,resumeStep,found,blocked,away,op,intr,refuses,readIfNext,peekAnswer?,
      setKernel,setReleased_eq,liftM,monadLift,MonadLift.monadLift,StateT.lift,
      bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,get,getThe,MonadStateOf.get,
      StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
      notIntr,normal,transfer,getTask,phase,quiet,statePure_apply,order,outputs,out]
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have wrapped : body.run {initial with failedGrowths := some []} = .ok (0,out) := by
    simp [body,withDriverReleaseOnCompletion,StateT.run,get,getThe,MonadStateOf.get,StateT.get,
      bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,initial,found,raw,
      show out.kernel.task? pid1 = some afterTask from endFound,phase]
  have grown := VM.growingStacks_run_ok body initial out 0 wrapped
  change Syscalls.run k _ (growingStacks body) cpu = _
  simp only [Syscalls.run,runOutcome,StateT.run_map,initial] at grown ⊢
  rw [grown]; cases rest <;> rfl

end ProvableZdr.Gate.Contracts.Wire
