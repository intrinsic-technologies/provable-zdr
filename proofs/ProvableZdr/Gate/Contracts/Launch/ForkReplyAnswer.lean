import ProvableZdr.Gate.Contracts.Launch.ForkReplyLookups
import ProvableZdr.Gate.Contracts.Launch.ForkParentFrame

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

/-- The positive signed parent return identifies the allocated ID in the
answer list: a failed fork returns a negative errno (lean-x86 `Clone.Choice`). -/
theorem fork_answer_of_positive {k : KernelData} {ans : List Answer} {cpu : CpuInfo}
    {v : BitVec 64} {last : Context} {owner : Tid} (cur : k.current = some owner)
    (positive : 0 < v.toInt) (ran : Fork.execute.run {kernel := k,answers := ans,cpu} = .ok (v,last)) :
    ∃ rest, ans = .value v.toInt.toNat :: rest ∧ k.pidInUse ⟨v.toInt.toNat⟩ = false := by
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
    obtain ⟨same, first⟩ := clone_choice_read read
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = k)
    cases choice with
    | failed err allowed =>
      simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -⟩ := ran
      have neg : err.result.toInt < 0 := by
        change (BitVec.ofInt 64 (-(err.val : Int))).toInt < 0
        obtain ⟨lo,hi⟩ := err.property
        rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
        omega
      omega
    | created tid valid unused copied =>
      have answered : ans = .value tid.val :: ac := first tid valid unused copied rfl
      simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,cur,
        getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
        StateT.set,set,MonadStateOf.set] at ran
      obtain ⟨rfl, -⟩ := ran
      have bounds := valid
      have signed : (BitVec.ofNat 64 tid.val).toInt = (tid.val : Int) := by
        unfold pidMaxLimit at bounds
        rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
      rw [signed, Int.toNat_natCast]
      exact ⟨ac, answered, unused⟩

end ProvableZdr.Gate.Proof
