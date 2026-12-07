import ProvableZdr.Gate.Contracts.Launch.Fork
import LinuxUser.Syscalls.Fork

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

/-- A successful invocation of the fork handler passed each parent-resource
lookup before inspecting its allocation answer. -/
theorem fork_success_lookups {k : KernelData} {ans : List Answer} {cpu : CpuInfo}
    {v : BitVec 64} {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := ans,cpu} = .ok (v,last)) :
    ∃ parent entry proc space files fs, k.currentTask? = some parent ∧ parent.phase = .syscall entry ∧
      k.currentProcess? = some proc ∧ k.currentSpace? = some space ∧
      k.currentFileTable? = some files ∧ k.currentFsContext? = some fs ∧
      k.driverLeavesUnspecified .fork = false := by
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
  cases parentEq : k.currentTask?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i parent
  cases phase : parent.phase <;> try (exfalso; simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, * ] at ran <;> contradiction)
  cases procEq : k.currentProcess?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i proc
  cases spaceEq : k.currentSpace?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i space
  cases driver : k.driverLeavesUnspecified .fork
  case true =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  cases filesEq : k.currentFileTable?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i files
  cases fsEq : k.currentFsContext?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i fs
  exact ⟨_,_,_,_,_,_,rfl,phase,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Gate.Proof
