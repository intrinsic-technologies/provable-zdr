import ProvableZdr.Gate.Contracts.CallSetup.ForkMemory
import ProvableZdr.Gate.Contracts.Launch.ForkCreated
import ProvableZdr.Gate.Contracts.Launch.ForkParentFrame
import LinuxUser.Syscalls.Fork

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

/-- The successful PID-1 fork handler preserves the selected PID, the
parent's pending task up to its cleared `PF_NPROC_EXCEEDED` flag (`forkSettled`, lean-x86)
and its address-space lookup. The only
backing change is the private-page duplication. The open-file descriptions
and KVM state survive the handler's file-table copy. -/
theorem fork_handler_kernel {k : KernelData} {entry : SyscallEntry} {parent : Task}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some pid1) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (home : parent.space = ⟨0⟩) (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit)
    (fresh : k.pidInUse ⟨id⟩ = false) (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    last.kernel.current = some pid1 ∧ last.kernel.task? pid1 = some (forkSettled parent) ∧
      last.kernel.space? parent.space = some space ∧
      last.kernel.backing = (space.duplicate k.backing).2 ∧
      last.kernel.openFiles = k.openFiles ∧ last.kernel.drivers.kvm = k.drivers.kvm := by
  have found : k.task? pid1 = some parent := by simpa [KernelData.currentTask?,cur] using task
  have source : k.space? parent.space = some space := by simpa [KernelData.currentSpace?,task] using vm
  have newTask : (⟨id⟩ : Tid) ≠ pid1 := by
    intro eq
    have : id = 1 := congrArg Tid.val eq
    omega
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,setKernel,
    task,phase,process,vm,table,context,cur,spec,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  -- lean-x86: the TID comes from `Clone.Choice.read`, which here takes the `.value id` answer.
  split at ran
  · contradiction
  rename_i r read
  obtain ⟨choice, ctx⟩ := r
  obtain ⟨rfl, valid, unused, copied, rfl⟩ := clone_choice_read_value read
  simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,cur,
    getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
    StateT.set,set,MonadStateOf.set] at ran
  first | obtain ⟨-, rfl⟩ := ran | obtain rfl := ran
  have cmp : compare (⟨id⟩ : Tid) pid1 ≠ .eq := fun h => newTask (Std.LawfulEqCmp.eq_of_compare h)
  have at1 : k.tasks[pid1]? = some parent := by
    simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · simp [Id.run, KernelData.setTask, KernelData.modifyTask, cur]
  · simp only [KernelData.task?, KernelData.setTask, KernelData.modifyTask, Id.run,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_modify, cmp,
      Std.ReflCmp.compare_self, reduceIte, at1, Option.map_some]
    rfl
  · simp only [home] at source ⊢
    simpa [KernelData.space?, KernelData.setTask, KernelData.modifyTask, Id.run, Std.TreeMap.getElem?_insert,
      Nat.add_comm 1] using source

/-- The successful PID-1 fork handler preserves the selected PID, the
parent's pending task and its address-space lookup. The only
backing change is the private-page duplication. -/
theorem fork_handler_parent {k : KernelData} {entry : SyscallEntry} {parent : Task}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some pid1) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (home : parent.space = ⟨0⟩) (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit)
    (fresh : k.pidInUse ⟨id⟩ = false) (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    last.kernel.current = some pid1 ∧ last.kernel.task? pid1 = some (forkSettled parent) ∧
      last.kernel.space? parent.space = some space ∧
      last.kernel.backing = (space.duplicate k.backing).2 := by
  obtain ⟨current,saved,mapping,back,_,_⟩ := fork_handler_kernel cur task phase process vm table context spec
    home id lo hi fresh rest cpu ran
  exact ⟨current,saved,mapping,back⟩

/-- Every current saved return slot survives the concrete successful fork
handler, including a slot of an older suspended caller. -/
theorem fork_handler_slot {h s f} (m : Control.MachineControl h s) (old : SlotSaved s f)
    {entry : SyscallEntry} {parent : Task} {proc : Process} {space : AddressSpace}
    {files : FileTable} {fs : FsContext} (cur : s.external.current = some pid1)
    (task : s.external.currentTask? = some parent) (phase : parent.phase = .syscall entry)
    (process : s.external.currentProcess? = some proc) (vm : s.external.currentSpace? = some space)
    (table : s.external.currentFileTable? = some files) (context : s.external.currentFsContext? = some fs)
    (spec : s.external.driverLeavesUnspecified .fork = false) (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit)
    (fresh : s.external.pidInUse ⟨id⟩ = false) (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := s.external,answers := .value id :: rest,cpu} =
      .ok (BitVec.ofNat 64 id,last)) : SlotSaved {s with external := last.kernel} f := by
  have found : s.external.task? pid1 = some parent := by simpa [KernelData.currentTask?,cur] using task
  have home := m.images.taskSpace _ found
  have source : s.external.space? ⟨0⟩ = some space := by simpa [KernelData.currentSpace?,task,home] using vm
  obtain ⟨_,kept,target,back⟩ := fork_handler_parent cur task phase process vm table context spec
    home id lo hi fresh rest cpu ran
  exact fork_parent_slot m old found kept source target back

end ProvableZdr.Gate.Proof.CallSetup
