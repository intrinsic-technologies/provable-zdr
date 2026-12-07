import ProvableZdr.Gate.Contracts.Launch.ForkReplyLookups
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls
private abbrev pid1 : Tid := ⟨1⟩

/-- The caller's task after a fork that creates a task: `copy_process` clears the caller's
`PF_NPROC_EXCEEDED` (lean-x86). A failed fork leaves it as it was, so a fork keeps the caller's
task up to this flag: all of its other fields, such as its phase, saved entry, pending signals and
rseq fields, are kept. -/
def forkSettled (t : Task) : Task := { t with credentials.processLimitFlag := .clear }

/-- A task found where PID 1's task was before a fork (`fork_parent_frame`) is that task up to its
credentials, which hold the cleared flag. -/
theorem forkSettled_found {a b : Option Task} (same : a.map forkSettled = b.map forkSettled) {t : Task}
    (found : a = some t) : ∃ t0, b = some t0 ∧ t = { t0 with credentials := t.credentials } := by
  subst found
  cases b with
  | none => cases same
  | some t0 =>
    refine ⟨t0, rfl, ?_⟩
    have eq := Option.some.inj same
    cases t
    cases t0
    simp only [forkSettled, Task.mk.injEq] at eq ⊢
    simp only [eq, and_self, and_true, true_and]

/-- Reading the clone's choice consumes answers only; a created task's TID is the first answer. -/
theorem clone_choice_read {kernel : KernelData} {arguments : Clone.Arguments} {files : FileTable}
    {ctx ctx' : Context} {c : Clone.Choice kernel arguments files}
    (read : Clone.Choice.read kernel arguments files ctx = .ok (c, ctx')) :
    ctx' = { ctx with answers := ctx'.answers } ∧
      ∀ tid valid unused copied, c = .created tid valid unused copied →
        ctx.answers = .value tid.val :: ctx'.answers := by
  obtain ⟨kern, answers, events, growths, cpu⟩ := ctx
  cases answers with
  | nil =>
    simp [Clone.Choice.read, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      throw, throwThe, MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
  | cons a rest =>
    cases a <;> simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
    all_goals repeat' (first
      | (simp only [StateT.pure, pure, Except.pure, StateT.lift, StateT.bind, bind, Except.bind, StateT.get,
          get, getThe, MonadStateOf.get, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq,
          Prod.mk.injEq, reduceCtorEq, noAnswerLeft] at read)
      | (split at read))
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := read; exact ⟨rfl, fun _ _ _ _ h => by cases h; rfl⟩)
      | (obtain ⟨rfl, rfl⟩ := read; exact ⟨rfl, fun _ _ _ _ h => nomatch h⟩)

/-- A completed raw fork preserves PID 1's task up to its `PF_NPROC_EXCEEDED` flag (`forkSettled`),
on both error and allocation answers. -/
theorem fork_parent_frame {k : KernelData} {ans : List Answer} {cpu : CpuInfo}
    {v : BitVec 64} {last : Context} (cur : k.current = some pid1)
    (ran : Fork.execute.run {kernel := k,answers := ans,cpu} = .ok (v,last)) :
    (last.kernel.task? pid1).map forkSettled = (k.task? pid1).map forkSettled ∧ last.kernel.current = k.current ∧
      last.kernel.openFiles = k.openFiles ∧ last.kernel.drivers.kvm = k.drivers.kvm := by
  obtain ⟨parent,entry,proc,space,files,fs,task,phase,process,vm,table,context,spec⟩ := fork_success_lookups ran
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
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, -⟩ := clone_choice_read read
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = k)
    cases choice with
    | failed error allowed =>
      simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, rfl⟩ := ran
      exact ⟨rfl, rfl, rfl, rfl⟩
    | created tid valid unused copied =>
      have other : tid ≠ pid1 := by
        intro eq
        have := congrArg Tid.val eq
        change tid.val = 1 at this
        omega
      simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,cur,
        getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
        StateT.set,set,MonadStateOf.set] at ran
      obtain ⟨-, rfl⟩ := ran
      have cmp : compare tid pid1 ≠ .eq := fun h => other (Std.LawfulEqCmp.eq_of_compare h)
      have keep : ∀ o : Option Task,
          (o.map fun t => { t with credentials.processLimitFlag := .clear }).map forkSettled = o.map forkSettled := by
        intro o; cases o <;> rfl
      refine ⟨?_, by simp [Id.run, KernelData.modifyTask, KernelData.setTask, cur], rfl, rfl⟩
      simp only [KernelData.task?, KernelData.setTask, KernelData.modifyTask, Id.run,
        Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_modify, cmp,
        Std.ReflCmp.compare_self, reduceIte]
      exact keep _

theorem fork_parent_task {k : KernelData} {ans : List Answer} {cpu : CpuInfo}
    {v : BitVec 64} {last : Context} (cur : k.current = some pid1)
    (ran : Fork.execute.run {kernel := k,answers := ans,cpu} = .ok (v,last)) :
    (last.kernel.task? pid1).map forkSettled = (k.task? pid1).map forkSettled :=
  (fork_parent_frame cur ran).1

end ProvableZdr.Gate.Proof
