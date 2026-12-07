import ProvableZdr.Gate.Proof.MachineProcsForkTables
import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude

private theorem fsCompare (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare,instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [fsCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

/-- Every allocated filesystem context satisfies the given predicate. -/
def All (q : FsContext → Prop) (k : KernelData) : Prop :=
  ∀ id fs, k.fsContext? id = some fs → q fs

variable {q : FsContext → Prop}

private theorem all_load {p exe argv env cfg boot choice s}
    (load : (Loader.loadInit p exe argv env cfg boot choice).toOption = some s)
    (root : q boot.fsContext) : All q s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build load
  intro id fs found
  change ((∅ : Std.TreeMap FsContextId FsContext compare).insert ⟨0⟩ boot.fsContext).get? id = some fs at found
  simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact root
  · cases found

theorem All.boot (initial : q {umask := 0o022, currentDirectory := 0}) {b s} (loaded : sBoot installed gateElf b = some s) : All q s.external := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe,Except.toOption] at loaded
  | ok image =>
    simp only [exe,Except.toOption] at loaded
    exact all_load (p := P) (exe := image) (argv := b.arguments) (env := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded initial

theorem All.copy {k u : KernelData} (old : All q k)
    {sourceId copyId : FsContextId} {ctx : FsContext} (source : k.fsContext? sourceId = some ctx)
    (installed : u.fsContexts = k.fsContexts.insert copyId ctx) : All q u := by
  intro id fs found
  simp only [KernelData.fsContext?,installed,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact old _ _ source
  · exact old id fs found

theorem All.erase {k u : KernelData} (old : All q k)
    {removed : FsContextId} (change : u.fsContexts = k.fsContexts.erase removed) : All q u := by
  intro id fs found
  simp only [KernelData.fsContext?,change,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact old id fs found

open LinuxUser.Syscalls in
/-- The actual successful fork handler inserts a copy of the parent filesystem context. -/
theorem All.fork {c out : Context} {v : BitVec 64} {owner task entry group parent files fs n rest}
    (all : All q c.kernel)
    (current : c.kernel.current = some owner) (caller : c.kernel.currentTask? = some task)
    (pending : task.phase = .syscall entry) (process : c.kernel.currentProcess? = some group)
    (space : c.kernel.currentSpace? = some parent) (table : c.kernel.currentFileTable? = some files)
    (context : c.kernel.currentFsContext? = some fs)
    (drivers : c.kernel.driverLeavesUnspecified .fork = false)
    (answers : c.answers = .value n :: rest) (lo : 1 < n) (hi : n < pidMaxLimit)
    (fresh : c.kernel.pidInUse ⟨n⟩ = false)
    (ran : Fork.execute.run c = .ok (v,out)) :
    All q out.kernel := by
  have source : c.kernel.fsContext? task.fsContext = some fs := by
    simpa only [KernelData.currentFsContext?,caller,Option.bind_some] using context
  -- lean-x86: the TID comes from `Clone.Choice.read`; walked as in `Procs.fork_allocation_rows`.
  obtain ⟨k, ans, es, gs, cpu⟩ := c
  simp only at all current caller process space table context drivers answers fresh source ⊢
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
    obtain ⟨_, _, _, _, made⟩ := Procs.clone_choice_created rfl read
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
    exact all.copy source rfl

theorem of_table_eq {k u : KernelData} (eq : u.fsContexts = k.fsContexts)
    (old : All q k) : All q u := by
  intro id fs found
  exact old id fs (by simpa only [KernelData.fsContext?,eq] using found)

theorem repair_table {k u : KernelData} {tid trap} (ran : Attempt.repairWrite? k tid trap = some u) :
    u.fsContexts = k.fsContexts := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,t,_,m,_,_,_,after,copy,rfl⟩ := ran
  change after.fsContexts = k.fsContexts
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
  rfl

theorem grow_table {k u : KernelData} {tid trap fails} (ran : Attempt.growStack? k tid trap fails = some u) :
    u.fsContexts = k.fsContexts := by
  unfold Attempt.growStack? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
  obtain ⟨_,_,_,_,tail⟩ := ran
  split at tail <;> try contradiction
  cases Option.some.inj tail
  unfold StackGrowth.grow
  split <;> rfl

theorem All.network {s u : KernelState} {p id ev es} (old : All q s.external)
    (ran : Engine.step p s (.network id ev) = .next u es) : All q u.external :=
  of_table_eq (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fsContexts)
    (EngineProjection.network_view ran)) old

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
