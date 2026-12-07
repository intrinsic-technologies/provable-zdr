import ProvableZdr.Gate.Contracts.Launch.Fork
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import LinuxUser.Syscalls.Fork
import LinuxUserProofs.VM.OpenFresh

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

private theorem fsCompare (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [fsCompare] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

/-- Reading the clone's choice on an allocation answer creates that TID and consumes only that
answer (lean-x86). -/
theorem clone_choice_read_value {kernel : KernelData} {arguments : Clone.Arguments}
    {files : FileTable} {kc : KernelData} {id : Nat} {rest : List Answer} {events : List Event}
    {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}
    {c : Clone.Choice kernel arguments files} {ctx' : Context}
    (read : Clone.Choice.read kernel arguments files ⟨kc, .value id :: rest, events, growths, cpu⟩ =
      .ok (c, ctx')) :
    ctx' = ⟨kc, rest, events, growths, cpu⟩ ∧
      ∃ valid unused copied, c = .created ⟨id⟩ valid unused copied := by
  simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
    MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
  repeat' (first
    | (simp only [StateT.pure, pure, Except.pure, StateT.lift, StateT.bind, bind, Except.bind, StateT.get,
        get, getThe, MonadStateOf.get, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq,
        Prod.mk.injEq, reduceCtorEq, noAnswerLeft] at read)
    | (split at read))
  all_goals (obtain ⟨rfl, rfl⟩ := read; exact ⟨rfl, _, _, _, rfl⟩)

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- In the successful fork handler the new task starts parked with the zero
return context, and its space and backing come from the same duplication. -/
theorem fork_created_resources_and_credentials {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    ∃ t, last.kernel.task? ⟨id⟩ = some t ∧ t.credentials = parent.credentials ∧ t.phase = .parked (entry.complete 0) ∧
      last.kernel.space? t.space = some (space.duplicate k.backing).1 ∧
      last.kernel.backing = (space.duplicate k.backing).2 ∧
      last.kernel.fileTable? t.fileTable = some files.copy ∧
      last.kernel.fsContext? t.fsContext = some fs ∧
      last.kernel.openFiles = k.openFiles ∧ last.kernel.pipes = k.pipes ∧ last.kernel.drivers.nsmRequests = k.drivers.nsmRequests ∧
      ∃ group, last.kernel.process? (⟨id⟩ : Tid).toProcessId = some group ∧ group.parentThread = some owner := by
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
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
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
  let child := Rseq.onFork false parent { parent with
    process := (⟨id⟩ : Tid).toProcessId
    space := ⟨1 + k.spaces.foldl (fun n key _ => max n key.val) 0⟩
    fileTable := ⟨1 + (k.fileTables.toList.map (·.1.val)).foldl max 0⟩
    fsContext := ⟨1 + (k.fsContexts.toList.map (·.1.val)).foldl max 0⟩
    processCpuSample := none, threadOrder := 0, signalStack := parent.signalStack, pendingSignals := []
    sharedSignalWake := false, phase := .parked (entry.complete 0), clearChildTid := 0
    schedAttrs := parent.schedAttrs.onFork, defaultTimerSlack := parent.timerSlack
    robustHead := 0 }
  refine ⟨child, ?_, rfl, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp [KernelData.task?, KernelData.setTask, KernelData.modifyTask, Id.run, child]
  · rfl
  · simp [KernelData.space?, KernelData.setTask, KernelData.modifyTask, Id.run, child, Rseq.onFork]
  · simp [KernelData.fileTable?, Id.run, child, Rseq.onFork]
  · simp [KernelData.fsContext?, Id.run, child, Rseq.onFork]
  · simp [KernelData.process?, KernelData.setTask, KernelData.modifyTask, Id.run]

theorem fork_created_resources {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    ∃ t, last.kernel.task? ⟨id⟩ = some t ∧ t.phase = .parked (entry.complete 0) ∧
      last.kernel.space? t.space = some (space.duplicate k.backing).1 ∧
      last.kernel.backing = (space.duplicate k.backing).2 ∧
      last.kernel.fileTable? t.fileTable = some files.copy ∧
      last.kernel.fsContext? t.fsContext = some fs ∧
      last.kernel.openFiles = k.openFiles ∧ last.kernel.pipes = k.pipes ∧ last.kernel.drivers.nsmRequests = k.drivers.nsmRequests ∧
      ∃ group, last.kernel.process? (⟨id⟩ : Tid).toProcessId = some group ∧ group.parentThread = some owner := by
  obtain ⟨t,found,_,rows⟩ := fork_created_resources_and_credentials cur task phase process vm table context spec
    id lo hi fresh rest cpu ran
  exact ⟨t,found,rows⟩

theorem fork_created_task_and_process {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    ∃ t, last.kernel.task? ⟨id⟩ = some t ∧ t.phase = .parked (entry.complete 0) ∧
      last.kernel.space? t.space = some (space.duplicate k.backing).1 ∧
      last.kernel.backing = (space.duplicate k.backing).2 ∧
      ∃ group, last.kernel.process? (⟨id⟩ : Tid).toProcessId = some group ∧ group.parentThread = some owner := by
  obtain ⟨t, found, parked, copied, backing, _, _, _, _, _, group⟩ :=
    fork_created_resources cur task phase process vm table context spec id lo hi fresh rest cpu ran
  exact ⟨t, found, parked, copied, backing, group⟩

end ProvableZdr.Gate.Proof
