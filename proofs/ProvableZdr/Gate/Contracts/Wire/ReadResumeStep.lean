import ProvableZdr.Gate.Contracts.Wire.ReadResume
import LinuxUserProofs.Process.CloseFrame

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem read_ops (task entry it) :
    waitOperations pid1 task entry (.socket (.vsock (.receive it))) =
      ⟨.asCurrent (Socket.Vsock.resumeTransfer it false false),some (Socket.Vsock.resumeTransfer it false true),true⟩ := rfl

/-- A resume of a signal-quiet reader must select the ordinary receive
operation. Stack-growth retries can supply different packets to this step. -/
theorem resume_step_receive {ctx finish : Context} {task entry it z}
    (found : ctx.kernel.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : ctx.kernel.current ≠ some pid1) (quiet : task.signalPending = false)
    (step : (resumeStep pid1).run ctx = .ok (z,finish)) :
    ctx.answers.head? ≠ some Answer.interrupt ∧ ∃ out after,
      (Socket.Vsock.resumeTransfer it false false).run {ctx with kernel := resumeKernel ctx.kernel task entry} =
        .ok (out,after) := by
  have normal : ctx.answers.head? ≠ some Answer.interrupt := by
    intro intr
    cases packet : ctx.answers with
    | nil => simp [packet] at intr
    | cons a tail =>
      simp [packet] at intr
      subst a
      simp [resumeStep,found,blocked,away,read_ops,quiet,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,StateT.run,get,getThe,MonadStateOf.get,
        StateT.get,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,packet,readAnswer,set,MonadStateOf.set,
        StateT.set] at step
      all_goals cases step
  refine ⟨normal,?_⟩
  cases handler : (Socket.Vsock.resumeTransfer it false false).run {ctx with kernel := resumeKernel ctx.kernel task entry} with
  | ok pair => obtain ⟨out,after⟩ := pair; exact ⟨out,after,rfl⟩
  | error stop =>
    change Socket.Vsock.resumeTransfer it false false {ctx with kernel := resumeKernel ctx.kernel task entry} = _ at handler
    simp only [resumeKernel] at handler
    simp [resumeStep,found,blocked,away,normal,read_ops,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,setKernel,StateT.run,get,getThe,
      MonadStateOf.get,StateT.get,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,modify,modifyGet,
      MonadStateOf.modifyGet,StateT.modifyGet,handler] at step
    all_goals cases step

/-- A descriptor still references the saved open description when the reader
returns. Releasing the old socket wait then emits no close event. -/
def DescriptorRetains (k : KernelData) (file : OpenFileId) : Prop :=
  ∃ id table fd desc, k.fileTable? id = some table ∧ table.descriptors.get? fd = some desc ∧ desc.openFileId = file

theorem DescriptorRetains.held {k file} (ref : DescriptorRetains k file) : k.openFileHeld file = true := by
  obtain ⟨id,table,fd,entry,found,look,rfl⟩ := ref
  exact TwoProcessFrame.held_of_descriptor k found look

theorem DescriptorRetains.of_tables {k u file} (ref : DescriptorRetains k file) (same : u.fileTables = k.fileTables) :
    DescriptorRetains u file := by
  simpa only [DescriptorRetains,KernelData.fileTable?,same] using ref

private def parkedReadTask (task : LinuxUser.Task) (entry : SyscallEntry) (it : SocketTransfer) (v : BitVec 64) :=
  let restart := if v = Errno.ERESTART_RESTARTBLOCK.result then
    some (Wait.socket (.vsock (.receive it))).restartBlock else task.restartBlock
  {task with phase := .parked (entry.complete v), restartBlock := restart}

/-- If receive returned, an accepted ordinary resume parks the measured syscall
return context and keeps the handler's events and address spaces. -/
theorem resume_step_read_return {ctx raw last : Context} {task entry it v z}
    (found : ctx.kernel.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : ctx.kernel.current ≠ some pid1) (normal : ctx.answers.head? ≠ some Answer.interrupt)
    (quiet : task.signalPending = false) (retained : DescriptorRetains ctx.kernel it.file)
    (handler : (Socket.Vsock.resumeTransfer it false false).run {ctx with kernel := resumeKernel ctx.kernel task entry}
      = .ok (.returns v,raw)) (tables : ReadTables (resumeKernel ctx.kernel task entry) raw.kernel)
    (step : (resumeStep pid1).run ctx = .ok (z,last)) :
    ∃ parked, last.kernel.task? pid1 = some parked ∧ parked.phase = .parked (entry.complete v) ∧
      parked.space = task.space ∧ last.events = raw.events ∧ last.kernel.spaces = raw.kernel.spaces ∧
      last.kernel.fileTables = ctx.kernel.fileTables ∧ last.kernel.openFiles = ctx.kernel.openFiles ∧
      last.kernel.drivers.kvm = ctx.kernel.drivers.kvm := by
  let issuing : LinuxUser.Task := {task with phase := .syscall entry}
  let parked := parkedReadTask task entry it v
  let final : KernelData := {raw.kernel.setTask pid1 parked with current := ctx.kernel.current}
  have running : raw.kernel.current = some pid1 := tables.current
  have active : raw.kernel.task? pid1 = some issuing := by
    have lookup : raw.kernel.task? pid1 = (resumeKernel ctx.kernel task entry).task? pid1 := by
      simp only [KernelData.task?,tables.tasks]
    rw [lookup]; simp [resumeKernel,issuing,task?_setTask]
  have current : raw.kernel.currentTask? = some issuing := by simp [KernelData.currentTask?,running,active]
  have held := (retained.of_tables (u := final) tables.descriptors).held
  have after : final.task? pid1 = some parked := by
    change (raw.kernel.setTask pid1 parked).task? pid1 = _; simp [task?_setTask]
  have order : (Wait.socket (.vsock (.receive it))).releaseOrder final.openFileHeld = [] := by
    simp [Wait.releaseOrder,Wait.references,SocketWait.references,held]
  have kEq : ({ctx.kernel with current := some pid1}.setTask pid1 {task with phase := .syscall entry}) =
      resumeKernel ctx.kernel task entry := rfl
  change Socket.Vsock.resumeTransfer it false false {ctx with kernel := resumeKernel ctx.kernel task entry} = _ at handler
  cases code : Errno.restartCode? v with
  | some code =>
    simp [resumeStep,found,blocked,away,normal,read_ops,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,setKernel,
      getCurrentTask,current,issuing,quiet,code,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
      bind,StateT.bind,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
      StateT.run,kEq,handler] at step
    all_goals cases step
  | none =>
    have result : (resumeStep pid1).run ctx = .ok (0,{raw with kernel := final}) := by
      simp [resumeStep,found,blocked,away,normal,read_ops,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,setKernel,
        getCurrentTask,current,issuing,running,code,getCurrent,modifyCurrentTask,modifyKernel,
        pure,StateT.pure,bind,StateT.bind,get,getThe,
        MonadStateOf.get,StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,StateT.run,
        Except.bind,Except.pure,kEq,handler]
      all_goals (try simp only [final,parked,parkedReadTask,issuing] at order
                 simp [order,setReleased_eq,KernelData.releaseOutputs_of_sockets,modify,modifyGet,
                   MonadStateOf.modifyGet,StateT.modifyGet,parked,parkedReadTask,final,issuing,pure,Except.pure,StateT.pure,bind,StateT.bind,Except.bind,StateT.run,
                   List.foldlM_nil])
    cases Except.ok.inj (step.symm.trans result)
    exact ⟨parked,after,rfl,rfl,rfl,rfl,tables.descriptors,tables.openFiles,tables.kvm⟩

/-- If the queue is still empty, the reader blocks again. The saved wait
itself retains the socket description, including if the descriptor was closed. -/
theorem resume_step_read_block {ctx raw last : Context} {task entry it z} {t' en'}
    (found : ctx.kernel.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : ctx.kernel.current ≠ some pid1) (normal : ctx.answers.head? ≠ some Answer.interrupt)
    (quiet : task.signalPending = false)
    (handler : (Socket.Vsock.resumeTransfer it false false).run {ctx with kernel := resumeKernel ctx.kernel task entry}
      = .ok (.blocked,raw)) (selected : raw.kernel.current = some pid1) (present : raw.kernel.task? pid1 = some t')
    (saved : t'.phase = .blocked en' (.socket (.vsock (.receive it))))
    (step : (resumeStep pid1).run ctx = .ok (z,last)) :
    last = {raw with kernel := {raw.kernel with current := ctx.kernel.current}} := by
  let final : KernelData := {raw.kernel with current := ctx.kernel.current}
  have target : final.task? pid1 = some t' := present
  have retain : final.openFileHeld it.file = true := by
    apply Bool.or_eq_true_iff.mpr; left
    apply Bool.or_eq_true_iff.mpr; right
    refine List.any_eq_true.mpr ⟨(pid1,t'),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr target,?_⟩
    simp [Task.heldWait,saved,Wait.references,SocketWait.references]
  have order : (Wait.socket (.vsock (.receive it))).releaseOrder final.openFileHeld = [] := by
    simp [Wait.releaseOrder,Wait.references,SocketWait.references,retain]
  have active : raw.kernel.currentTask? = some t' := by simp [KernelData.currentTask?,selected,present]
  have kEq : ({ctx.kernel with current := some pid1}.setTask pid1 {task with phase := .syscall entry}) =
      resumeKernel ctx.kernel task entry := rfl
  change Socket.Vsock.resumeTransfer it false false {ctx with kernel := resumeKernel ctx.kernel task entry} = _ at handler
  have result : (resumeStep pid1).run ctx = .ok (0,{raw with kernel := final}) := by
    simp [resumeStep,found,blocked,away,normal,quiet,read_ops,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,setKernel,
      getCurrentTask,active,saved,pure,
      StateT.pure,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,modify,modifyGet,
      MonadStateOf.modifyGet,StateT.modifyGet,StateT.run,Except.bind,Except.pure,kEq,handler]
    all_goals (try simp only [final] at order
               simp [order,setReleased_eq,KernelData.releaseOutputs_of_sockets,modify,modifyGet,
                 MonadStateOf.modifyGet,StateT.modifyGet,final,pure,Except.pure,StateT.pure,bind,StateT.bind,Except.bind,StateT.run,List.foldlM_nil])
  exact congrArg Prod.snd (Except.ok.inj (step.symm.trans result))

end ProvableZdr.Gate.Contracts.Wire
