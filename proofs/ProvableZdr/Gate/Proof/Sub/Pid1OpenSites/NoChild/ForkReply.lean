import ProvableZdr.Gate.Contracts.CallSetup.ForkDispatch

/-! # Copy of `CallSetup/ForkAnswer.lean` against the current fork error semantics

The main proof's `fork_reply_frames` (`Contracts/CallSetup/ForkAnswer.lean`) is not built in any view and
no longer compiles: `Clone.execute` now rejects a listed error answer unless it is
`ERESTARTNOINTR` with an unblocked pending signal, and `simp` exposes that check as a `Bool.rec`
on a `decide` that `split` cannot eliminate. Since lean-x86 the fork's TID or failure comes
from `Clone.Choice.read`; `fork_raw_cases` reads it as the re-pinned `ForkAnswer` does. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls X86 X86Proofs CallSetup

local macro "fork_reduce " run:ident : tactic =>
  `(tactic|
    (simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      getCurrent,readAnswer,setKernel,pure,StateT.pure,Except.pure,bind,StateT.bind,Except.bind,
      StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,StateT.get,StateT.set,
      StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,throw,throwThe,MonadExceptOf.throw,StateT.lift,Function.comp_apply, *] at $run:ident <;> try contradiction))

/-- Reading the clone's choice keeps the kernel. It is a failure, or the creation of the TID the
first answer names (lean-x86). -/
private theorem clone_choice_read_cases {kernel : KernelData} {arguments : Clone.Arguments}
    {files : FileTable} {kc : KernelData} {answers : List Answer} {events : List Event}
    {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}
    {c : Clone.Choice kernel arguments files} {ctx' : Context}
    (read : Clone.Choice.read kernel arguments files ⟨kc, answers, events, growths, cpu⟩ =
      .ok (c, ctx')) :
    ctx'.kernel = kc ∧ ((∃ err allowed, c = .failed err allowed) ∨
      ∃ id rest valid unused copied, answers = .value id :: rest ∧
        c = .created ⟨id⟩ valid unused copied) := by
  rcases answers with _ | ⟨a, rest⟩
  · simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
  · cases a
    all_goals first
      | (obtain ⟨rfl, valid, unused, copied, rfl⟩ := clone_choice_read_value read
         exact ⟨rfl, .inr ⟨_, rest, valid, unused, copied, rfl, rfl⟩⟩)
      | (simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
          MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
         repeat' (first
           | (simp only [StateT.pure, pure, Except.pure, StateT.lift, StateT.bind, bind, Except.bind,
               StateT.get, get, getThe, MonadStateOf.get, throw, throwThe, MonadExceptOf.throw,
               Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, noAnswerLeft] at read)
           | (split at read))
         all_goals (obtain ⟨rfl, rfl⟩ := read; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩))

/-- On a completed fork, an error leaves the kernel intact. An allocation
carries the exact fresh PID, resources and raw return used by the parent-frame proof. -/
private theorem fork_raw_cases {k : KernelData} {answers cpu v last} {parent : Task} {entry : SyscallEntry}
    (current : k.current = some pid1) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry)
    (raw : Fork.execute.run {kernel := k,answers,cpu} = .ok (v,last)) :
    last.kernel = k ∨
      ∃ id rest proc space files fs, answers = .value id :: rest ∧ v = BitVec.ofNat 64 id ∧
        1 < id ∧ id < pidMaxLimit ∧ k.pidInUse ⟨id⟩ = false ∧
        k.currentProcess? = some proc ∧ k.currentSpace? = some space ∧
        k.currentFileTable? = some files ∧ k.currentFsContext? = some fs ∧
        k.driverLeavesUnspecified .fork = false := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at raw
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute,fork,flag,flags,stack,
    Bool.false_and,Bool.true_and,Bool.or_false,Bool.not_false,Bool.false_eq_true,↓reduceIte] at raw
  cases proc : k.currentProcess? with
  | none => fork_reduce raw
  | some p =>
    cases vm : k.currentSpace? with
    | none => fork_reduce raw
    | some sp =>
      cases driver : k.driverLeavesUnspecified .fork with
      | true => fork_reduce raw
      | false =>
        cases files : k.currentFileTable? with
        | none => fork_reduce raw
        | some ft =>
          cases fs : k.currentFsContext? with
          | none => fork_reduce raw
          | some fsc =>
            fork_reduce raw
            -- lean-x86: the TID or the failure comes from `Clone.Choice.read`.
            split at raw
            · contradiction
            rename_i r read
            obtain ⟨choice, ctx⟩ := r
            obtain ⟨kept, failed | ⟨id, rest, valid, unused, copied, rfl, rfl⟩⟩ :=
              clone_choice_read_cases read
            · obtain ⟨err, allowed, rfl⟩ := failed
              fork_reduce raw
              first
                | (obtain ⟨-, rfl⟩ := raw; exact .inl kept)
                | (subst raw; exact .inl kept)
                | exact .inl (by simp_all)
            · fork_reduce raw
              obtain ⟨value,_⟩ := raw
              exact .inr ⟨id,rest,p,sp,ft,fsc,rfl,value.symm,valid.1,valid.2,unused,rfl,rfl,rfl,rfl,rfl⟩

/-- Recover the fork handler invocation behind the successful dispatch on this edge. -/
private theorem fork_completed_raw {k args answers cpu r}
    (dispatch : Syscalls.execute k 57 args answers cpu = .ok r) :
    ∃ value last, Fork.execute.run {kernel := k,answers,cpu} = .ok (value,last) := by
  let ctx : Context := {kernel := k,answers,cpu}
  cases raw : Fork.execute.run ctx with
  | ok pair => exact ⟨pair.1,pair.2,rfl⟩
  | error err =>
    have body : (Outcome.returns <$> Fork.execute).run ctx = .error err := by
      change (Fork.execute ctx).map (fun x => (Outcome.returns x.1,x.2)) = _
      change Fork.execute ctx = _ at raw
      rw [raw]
      rfl
    have fail : (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)).run ctx = .error err := by
      unfold withDriverReleaseOnReturn
      rw [StateT.run_bind,body]
      rfl
    have site : catalog.lookup (57 : BitVec 64) = some (Handler.returning fun _ => Fork.execute) := rfl
    unfold Syscalls.execute at dispatch
    rw [site] at dispatch
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)) cpu = _ at dispatch
    simp [runOutcome,ctx,fail,bind,Except.bind] at dispatch

/-- Every accepted fork answer with a quiet parent restores the saved syscall
context and preserves each caller return word, including after allocation failure. -/
theorem fork_reply_frames_copy {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) (notify : call.task.rseqNotify = false)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Control.selected u ∧ u.RIP = call.entry.returnPoint.rip ∧ stackPtr u = call.entry.context.get .rsp ∧
      ∀ f, SlotSaved s f → SlotSaved u f := by
  have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have task : s.external.currentTask? = some call.task := by
    simpa [KernelData.currentTask?,call.selected] using found
  have phase : call.task.phase = .syscall call.entry := by
    have seen : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
  obtain ⟨r,_,dispatch,_,_,done⟩ := fork_reply_dispatch inv pending nr step
  obtain ⟨v,last,raw⟩ := fork_completed_raw dispatch
  rcases fork_raw_cases call.selected task phase raw with same | allocation
  · have clean : VM.NoKvm last.kernel := same.symm ▸ inv.endpoint.noKvm
    have present : last.kernel.currentTask?.isSome = true := by simp [same,task]
    obtain ⟨out,kernel⟩ := fork_dispatch_kernel raw clean present dispatch
    obtain ⟨outcome,k,events⟩ := r
    change k = last.kernel at kernel
    have eq := kernel.trans same
    clear kernel
    subst k
    obtain ⟨active,pc,rsp,«slots»⟩ := syscall_resume_frame
      (r := ⟨outcome,s.external,events⟩) (caller := call) pending out
      (inv.endpoint.pid1Quiet.not_pending found) notify done
    exact ⟨active,pc,rsp,«slots»⟩
  · obtain ⟨id,rest,proc,space,files,fs,rfl,rfl,lo,hi,fresh,process,vm,ft,fc,spec⟩ := allocation
    exact fork_created_resume inv pending nr process vm ft fc spec id lo hi fresh rest raw notify step



end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
