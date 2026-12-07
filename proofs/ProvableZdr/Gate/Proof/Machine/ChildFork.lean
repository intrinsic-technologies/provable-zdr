import ProvableZdr.Gate.Proof.Machine.ChildExit
import ProvableZdr.Gate.Proof.MachineProcsForkTables

/-! # `fork` and the child fields

`fork` (57) is issued by PID 1 only, when no child exists (`procs`). The new task is a copy of
PID 1 under a fresh address space, a fresh descriptor table holding the same descriptors, and no
saved entry. On lean-x86 `copy_process` also clears the caller's `PF_NPROC_EXCEEDED`, so
the caller's row is `forkSettled` of its old row (`Made.tasks`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Forks

/-- What an accepted `fork` leaves: the kernel it had (an error reply), or one new task `⟨n⟩`. -/
structure Made (k u : KernelData) (task : Task) (proc : Process) (parent : AddressSpace)
    (files : FileTable) (n : Nat) (child : Task) (group : Process) : Prop where
  fresh : 1 < n
  tasks : ∃ owner, k.current = some owner ∧ u.tasks = (k.tasks.modify owner forkSettled).insert ⟨n⟩ child
  space : child.space.val = 1 + k.spaces.foldl (fun n id _ => max n id.val) 0
  table : child.fileTable.val = 1 + (k.fileTables.toList.map (·.1.val)).foldl max 0
  rseq : child.rseq = task.rseq
  parked : ∃ saved, child.phase = .parked saved
  spaces : u.spaces = k.spaces.insert child.space (parent.duplicate k.backing).1
  tables : u.fileTables = k.fileTables.insert child.fileTable files.copy
  groups : u.processes = k.processes.insert (⟨n⟩ : Tid).toProcessId group
  actions : group.signalActions = proc.signalActions
  files : u.openFiles = k.openFiles
  current : u.current = k.current
  host : u.hostFacts = k.hostFacts
  execs : u.pendingExecs = k.pendingExecs

namespace Made
variable {k u : KernelData} {task : Task} {proc : Process} {parent : AddressSpace} {files : FileTable}
  {n : Nat} {child : Task} {group : Process}

/-- The new task's row. -/
theorem task?_new (made : Made k u task proc parent files n child group) : u.task? ⟨n⟩ = some child := by
  obtain ⟨_, _, tasks⟩ := made.tasks
  simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]

/-- The successor's task rows: the child at `⟨n⟩`, the caller's row settled, every other row kept. -/
theorem task?_eq (made : Made k u task proc parent files n child group) {owner : Tid}
    (cur : k.current = some owner) (q : Tid) :
    u.task? q = if (⟨n⟩ : Tid) = q then some child else if owner = q then (k.task? q).map forkSettled
      else k.task? q := by
  obtain ⟨o, at_, tasks⟩ := made.tasks
  cases Option.some.inj (at_.symm.trans cur)
  have := task?_setTask (k.modifyTask owner forkSettled) ⟨n⟩ q child
  simp only [KernelData.task?, KernelData.setTask, KernelData.modifyTask] at this ⊢
  rw [tasks, this]
  split
  · rfl
  · exact Procs.task?_modifyTask k owner q forkSettled

/-- Rows other than the child's and the caller's are kept. -/
theorem task?_other (made : Made k u task proc parent files n child group) {owner : Tid}
    (cur : k.current = some owner) {q : Tid} (fresh : (⟨n⟩ : Tid) ≠ q) (other : owner ≠ q) :
    u.task? q = k.task? q := by
  rw [made.task?_eq cur]; simp [fresh, other]

/-- PID 1's row is kept up to the flag a fork clears, whether or not PID 1 is the caller. -/
theorem task?_pid1 (made : Made k u task proc parent files n child group) :
    (u.task? pid1).map forkSettled = (k.task? pid1).map forkSettled := by
  have other : (⟨n⟩ : Tid) ≠ pid1 := by
    intro eq
    have same := congrArg Tid.val eq
    have := made.fresh
    change n = 1 at same
    omega
  obtain ⟨o, cur, _⟩ := made.tasks
  rw [made.task?_eq cur, if_neg other]
  split
  · cases k.task? pid1 <;> rfl
  · rfl

/-- Every projection of PID 1's row that the flag reset keeps is kept by the fork. -/
theorem pid1_map (made : Made k u task proc parent files n child group) {β : Type} (f : Task → β)
    (keep : ∀ t, f (forkSettled t) = f t) : (u.task? pid1).map f = (k.task? pid1).map f := by
  have same := congrArg (Option.map f) made.task?_pid1
  simpa only [Option.map_map, Function.comp_def, keep] using same

end Made

set_option maxHeartbeats 1600000 in
/-- `fork` evaluated: an error reply leaves the kernel, an accepted TID makes one task. -/
theorem fork_run_storage {c u : Context} {v : BitVec 64} {owner : Tid} {task : Task} {entry : SyscallEntry}
    {proc : Process} {parent : AddressSpace} {files : FileTable} {fs : FsContext}
    (current : c.kernel.current = some owner) (caller : c.kernel.currentTask? = some task)
    (pending : task.phase = .syscall entry) (process : c.kernel.currentProcess? = some proc)
    (space : c.kernel.currentSpace? = some parent)
    (table : c.kernel.currentFileTable? = some files)
    (context : c.kernel.currentFsContext? = some fs)
    (ran : Fork.execute.run c = .ok (v, u)) :
    (u.kernel = c.kernel ∧ ∃ err : Errno, v = err.result) ∨
    ∃ n child group, Made c.kernel u.kernel task proc parent files n child group ∧
      v = BitVec.ofNat 64 n ∧ n < pidMaxLimit ∧ u.kernel.backing = (parent.duplicate c.kernel.backing).2 ∧ u.kernel.fileSystem = c.kernel.fileSystem := by
  obtain ⟨k, ans, es, gs, cpu⟩ := c
  simp only at current caller pending process space table context ⊢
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
  cases drivers : k.driverLeavesUnspecified .fork <;>
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,setKernel,
    caller,pending,process,space,table,context,current,drivers,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  case true =>
    -- main refuses a fork that would leave driver state unspecified (a KVM VM): a gap, never `.ok`.
    simp [throwThe, MonadExceptOf.throw, throw, StateT.lift, Function.comp_apply, bind, Except.bind] at ran
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, _⟩ := clone_choice_read read
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = k)
    cases choice with
    | failed error allowed =>
      simp [StateT.bind,StateT.get,StateT.pure,Except.bind,bind,pure,Except.pure] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact .inl ⟨rfl, error, rfl⟩
    | created tid valid unused copied =>
      obtain ⟨tv⟩ := tid
      simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,current,
        getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
        StateT.set,set,MonadStateOf.set] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact .inr ⟨tv, _, _, ⟨valid.1, ⟨owner, current, rfl⟩, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, rfl,
        rfl, by first | rfl | exact current.symm | simp [current], rfl, rfl⟩, rfl, valid.2, rfl, rfl⟩

theorem fork_run_image {c u : Context} {v : BitVec 64} {owner : Tid} {task : Task} {entry : SyscallEntry}
    {proc : Process} {parent : AddressSpace} {files : FileTable} {fs : FsContext}
    (current : c.kernel.current = some owner) (caller : c.kernel.currentTask? = some task)
    (pending : task.phase = .syscall entry) (process : c.kernel.currentProcess? = some proc)
    (space : c.kernel.currentSpace? = some parent)
    (table : c.kernel.currentFileTable? = some files)
    (context : c.kernel.currentFsContext? = some fs)
    (ran : Fork.execute.run c = .ok (v, u)) :
    (u.kernel = c.kernel ∧ ∃ err : Errno, v = err.result) ∨
    ∃ n child group, Made c.kernel u.kernel task proc parent files n child group ∧
      v = BitVec.ofNat 64 n ∧ n < pidMaxLimit ∧ u.kernel.backing = (parent.duplicate c.kernel.backing).2 := by
  rcases fork_run_storage current caller pending process space table context ran with refused | ⟨n, child, group, made, ret, bound, backing, _⟩
  · exact .inl refused
  · exact .inr ⟨n, child, group, made, ret, bound, backing⟩

theorem fork_run {c u : Context} {v : BitVec 64} {owner : Tid} {task : Task} {entry : SyscallEntry}
    {proc : Process} {parent : AddressSpace} {files : FileTable} {fs : FsContext}
    (current : c.kernel.current = some owner) (caller : c.kernel.currentTask? = some task)
    (pending : task.phase = .syscall entry) (process : c.kernel.currentProcess? = some proc)
    (space : c.kernel.currentSpace? = some parent)
    (table : c.kernel.currentFileTable? = some files)
    (context : c.kernel.currentFsContext? = some fs)
    (ran : Fork.execute.run c = .ok (v, u)) :
    u.kernel = c.kernel ∨ ∃ n child group, Made c.kernel u.kernel task proc parent files n child group := by
  rcases fork_run_image current caller pending process space table context ran with ⟨same, _⟩ |
      ⟨n, child, group, made, _⟩
  · exact .inl same
  · exact .inr ⟨n, child, group, made⟩

end Forks

end ProvableZdr.Gate.Proof
