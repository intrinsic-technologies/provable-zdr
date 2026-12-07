import ProvableZdr.Gate.Proof.MachineProcsFork
import LinuxUser.Syscalls.Fork
import ProvableZdr.Gate.Contracts.Launch.ForkParentFrame

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

/-- Tables installed together when fork publishes the child. The copied attributes
are the ones used by the process, signal and seccomp fields, and the saved fault record. On
lean-x86 `copy_process` also clears the caller's `PF_NPROC_EXCEEDED`
(`credentials.processLimitFlag`), so the caller's row is `forkSettled` of its old row. -/
structure ForkRows (k u : KernelData) (owner id : Tid) (parent child : Task)
    (oldGroup childGroup : Process) : Prop where
  tasks : u.tasks = (k.tasks.modify owner forkSettled).insert id child
  groups : u.processes = k.processes.insert id.toProcessId childGroup
  leader : child.process = id.toProcessId
  parentThread : childGroup.parentThread = some owner
  notifying : u.notifyingChild = k.notifyingChild
  actions : childGroup.signalActions = oldGroup.signalActions
  filters : child.seccompFilters = parent.seccompFilters
  fault : child.signalFault = parent.signalFault
  mask : child.blockedSignals = parent.blockedSignals
  signals : child.pendingSignals = []
  shared : childGroup.sharedPending = []
  host : u.hostFacts = k.hostFacts
  bounds : 1 < id.val ∧ id.val < pidMaxLimit
  parked : ∃ ctx, child.phase = .parked ctx
  rseq : child.rseq = parent.rseq
  refresh : child.rseqNotify = parent.rseq.isSome
  alive : childGroup.exitStatus = none
  hasLeader : childGroup.exitedLeader = none
  identity : childGroup.pidIdentity = none
  nextIdentity : u.nextPidIdentity = k.nextPidIdentity
  reaper : u.namespaceReaper = k.namespaceReaper
  execs : u.pendingExecs = k.pendingExecs
  resources : ∃ space files fs, u.spaces = k.spaces.insert child.space space ∧
    u.fileTables = k.fileTables.insert child.fileTable files ∧
    u.fsContexts = k.fsContexts.insert child.fsContext fs
  limits : childGroup.limits = oldGroup.limits

theorem task?_modifyTask (k : KernelData) (owner q : Tid) (f : Task → Task) :
    (k.modifyTask owner f).task? q = if owner = q then (k.task? q).map f else k.task? q := by
  simp only [KernelData.task?, KernelData.modifyTask, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify, Std.compare_eq_iff_eq]
  split
  · rename_i same; subst same; rfl
  · rfl

namespace ForkRows
variable {k u : KernelData} {owner id : Tid} {parent child : Task} {g g' : Process}

/-- The successor's task rows: the child at `id`, the caller's row settled, every other row kept. -/
theorem task?_eq (rows : ForkRows k u owner id parent child g g') (q : Tid) :
    u.task? q = if id = q then some child else if owner = q then (k.task? q).map forkSettled
      else k.task? q := by
  have := task?_setTask (k.modifyTask owner forkSettled) id q child
  simp only [KernelData.task?, KernelData.setTask, KernelData.modifyTask] at this ⊢
  rw [rows.tasks, this]
  split
  · rfl
  · exact task?_modifyTask k owner q forkSettled

theorem task?_owner (rows : ForkRows k u owner id parent child g g') (fresh : id ≠ owner) :
    u.task? owner = (k.task? owner).map forkSettled := by
  rw [rows.task?_eq]; simp [fresh]

end ForkRows

/-- Reading a clone choice from a TID answer creates a task: a failure needs an error answer. -/
theorem clone_choice_created {kernel : KernelData} {arguments : Clone.Arguments}
    {files : FileTable} {ctx ctx' : Context} {c : Clone.Choice kernel arguments files} {n : Nat}
    {rest : List Answer} (answers : ctx.answers = .value n :: rest)
    (read : Clone.Choice.read kernel arguments files ctx = .ok (c, ctx')) :
    ∃ tid valid unused copied, c = .created tid valid unused copied := by
  obtain ⟨kern, ans, events, growths, cpu⟩ := ctx
  simp only at answers
  subst answers
  simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
    MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
  repeat' (first
    | (simp only [StateT.pure, pure, Except.pure, StateT.lift, StateT.bind, bind, Except.bind, StateT.get,
        get, getThe, MonadStateOf.get, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq,
        Prod.mk.injEq, reduceCtorEq, noAnswerLeft] at read)
    | (split at read))
  all_goals first
    | (obtain ⟨rfl, -⟩ := read; exact ⟨_, _, _, _, rfl⟩)
    | (cases read)

theorem fork_allocation_rows {c out : Context} {v : BitVec 64} {owner task entry group parent files fs n rest}
    (current : c.kernel.current = some owner) (caller : c.kernel.currentTask? = some task)
    (pending : task.phase = .syscall entry) (process : c.kernel.currentProcess? = some group)
    (space : c.kernel.currentSpace? = some parent) (table : c.kernel.currentFileTable? = some files)
    (context : c.kernel.currentFsContext? = some fs)
    (drivers : c.kernel.driverLeavesUnspecified .fork = false)
    (answers : c.answers = .value n :: rest) (lo : 1 < n) (hi : n < pidMaxLimit)
    (fresh : c.kernel.pidInUse ⟨n⟩ = false)
    (ran : Fork.execute.run c = .ok (v,out)) :
    ∃ child childGroup, ForkRows c.kernel out.kernel owner ⟨n⟩ task child group childGroup := by
  obtain ⟨k, ans, es, gs, cpu⟩ := c
  simp only at current caller process space table context drivers answers fresh ⊢
  subst answers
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
    caller,pending,process,space,table,context,current,drivers,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, value⟩ := clone_choice_read read
    obtain ⟨_, _, _, _, made⟩ := clone_choice_created rfl read
    subst made
    rename_i tid valid unused copied
    have head := value tid valid unused copied rfl
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = k)
    obtain ⟨tv⟩ := tid
    simp only [List.cons.injEq, Answer.value.injEq] at head
    obtain ⟨rfl, -⟩ := head
    simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,current,
      getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
      StateT.set,set,MonadStateOf.set] at ran
    obtain ⟨-, rfl⟩ := ran
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨lo, hi⟩, ⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨(parent.duplicate k.backing).1, files.copy, fs, rfl, rfl, rfl⟩, rfl⟩

/-- Settling the caller's flag keeps every task's group. -/
theorem TaskLeaders.settle {k : KernelData} (old : TaskLeaders k) (owner : Tid) :
    TaskLeaders (k.modifyTask owner forkSettled) := by
  intro id t found
  rw [task?_modifyTask] at found
  split at found
  · obtain ⟨t0, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact old id t0 was
  · exact old id t found

end ProvableZdr.Gate.Proof.Procs
