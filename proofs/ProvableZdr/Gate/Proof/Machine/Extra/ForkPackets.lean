import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Contracts.Launch.ForkParentFrame
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveResume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Syscalls

/-- The clone choice stops only on its reply (lean-x86): a missing, invalid or trailing
answer, or an errno outside `Clone.mayFailWith` as the sole answer, which is an environment gap. -/
private theorem choiceStop {kernel : KernelData} {arguments : Clone.Arguments} {files : FileTable}
    {ctx : Context} {stop} (read : Clone.Choice.read kernel arguments files ctx = .error stop) :
    Boot.QuietStop stop := by
  obtain ⟨kern, answers, events, growths, cpu⟩ := ctx
  cases answers with
  | nil =>
    simp [Clone.Choice.read, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      throw, throwThe, MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
    subst read
    exact .input _
  | cons a rest =>
    cases a <;> simp [Clone.Choice.read, readAnswer, noAnswerLeft, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure, StateT.lift] at read
    all_goals repeat' (first
      | (simp only [StateT.pure, pure, Except.pure, StateT.lift, StateT.bind, bind, Except.bind, StateT.get,
          get, getThe, MonadStateOf.get, throw, throwThe, MonadExceptOf.throw, Except.error.injEq,
          reduceCtorEq, noAnswerLeft] at read)
      | (split at read))
    all_goals first
      | (subst read; first | exact .input _ | exact .environment _)
      | exact .input _
      | exact .environment _

/-- Fork's single oracle answer either stops the call quietly or returns. PID 1's fork reads no
other state that could stop it: the task, its resources and the KVM check are all present. -/
private theorem rawForkPackets {k : KernelData} {task entry proc space files fs}
    (answers : List Answer) (cpu : CpuInfo) (cur : k.current = some pid1)
    (caller : k.currentTask? = some task) (phase : task.phase = .syscall entry)
    (process : k.currentProcess? = some proc) (vm : k.currentSpace? = some space)
    (table : k.currentFileTable? = some files) (context : k.currentFsContext? = some fs)
    (driver : k.driverLeavesUnspecified .fork = false) :
    (∃ stop, Fork.execute.run {kernel := k, answers, cpu} = .error stop ∧ Boot.QuietStop stop) ∨
      ∃ v last, Fork.execute.run {kernel := k, answers, cpu} = .ok (v,last) := by
  cases ran : Fork.execute.run {kernel := k, answers, cpu} with
  | ok p => exact .inr ⟨p.1, p.2, rfl⟩
  | error stop =>
    refine .inl ⟨stop, rfl, ?_⟩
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
      caller,phase,process,vm,table,context,cur,driver,pure,StateT.pure,Except.pure,
      bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
      StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
      throw,MonadExceptOf.throw] at ran
    split at ran
    · rename_i err read
      cases ran
      exact choiceStop read
    · rename_i r read
      obtain ⟨choice, ctx⟩ := r
      obtain ⟨same, -⟩ := clone_choice_read read
      obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
      cases (congrArg Context.kernel same : kc = k)
      cases choice with
      | failed error allowed =>
        simp only [StateT.pure, pure, Except.pure, reduceCtorEq] at ran
      | created tid valid unused copied =>
        simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,cur,
          getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
          StateT.set,set,MonadStateOf.set] at ran

/-- The PID-1 fork consumes one answer. A quiet stop ends the reply, and a valid packet keeps the
same parent pending for completion, including across allocation of the child and the post-return
driver release. A returned restart code (lean-x86, `Clone.mayFailWith`) is the engine's
environment gap `Clone.unmodeledRestart`: `NoChildAtFork` leaves PID 1 the only task and it has
no unblocked signal. -/
theorem pid1_fork_packets {h s} (src : SourceFacts h s) (answers : List Answer)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 57) :
    (∃ stop, Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .error stop ∧ Boot.QuietStop stop) ∨
    (∃ r, replySafe.Direct pid1 r ∧ Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) ∨
    ∃ r, Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r ∧ Quiet.SafeResult (Engine.completeSyscall P s pid1 r) := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?, cur, found]
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨⟨proc, p⟩, ⟨space, sp⟩, ⟨files, ft⟩, ⟨fs, fc⟩⟩ := KernelFrame.task_resources facts.tasks found
    (by simp [Task.holdsResources, Task.exitWork, phase])
  have q := src.machine.pid1.pid1Quiet
  have own := facts.leaders pid1 _ found
  have shared : s.external.sharedPending call.task = [] := by
    simp only [KernelData.sharedPending, p, Option.map_some, Option.getD_some]
    exact q.group proc (own ▸ p)
  have quiet : call.task.unblockedSignals (call.task.pendingSignals ++ s.external.sharedPending call.task) = [] := by
    simp [(q.task _ found).1, shared, Task.unblockedSignals]
  have clean := src.machine.pid1.noKvm
  have driver : s.external.driverLeavesUnspecified .fork = false := by
    simp [KernelData.driverLeavesUnspecified, ← Std.TreeMap.isEmpty_toList, clean.vms]
  have packet := rawForkPackets (proc := proc) (space := space) (files := files) (fs := fs) answers (Engine.cpuInfo P) cur caller phase
    (by simp [KernelData.currentProcess?, caller, p]) (by simp [KernelData.currentSpace?, caller, sp])
    (by simp [KernelData.currentFileTable?, caller, ft]) (by simp [KernelData.currentFsContext?, caller, fc])
    driver
  let body := Outcome.returns <$> Fork.execute
  change (∃ stop, runOutcome _ _ (withDriverReleaseOnReturn body) _ = .error stop ∧ _) ∨ _
  rcases packet with ⟨stop, refused, stopped⟩ | ⟨v, last, ran⟩
  · left
    exact ⟨stop, runOutcome_release_error _ _ body _ (by simp only [body, StateT.run_map, refused]; rfl), stopped⟩
  · obtain ⟨row, current, opened, kvm⟩ := fork_parent_frame cur ran
    obtain ⟨t, lookup, kept⟩ := forkSettled_found row.symm found
    have phase' : t.phase = call.task.phase := (congrArg Task.phase kept).symm
    have atCurrent := current.trans cur
    have present : last.kernel.currentTask?.isSome = true := by
      simp only [KernelData.currentTask?, atCurrent, Option.bind_some]
      exact (congrArg Option.isSome lookup).trans rfl
    have free : NoKvm last.kernel := ⟨fun i f hit => clean.files i f (opened ▸ hit), kvm ▸ clean.vms⟩
    have mapped : body.run {kernel := s.external, answers, cpu := Engine.cpuInfo P} = .ok (.returns v, last) := by
      simp only [body, StateT.run_map, ran]; rfl
    have keep := withDriverReleaseOnReturn_run_returns body _ _ v mapped free.allKvmReferenced present
    simp only [StateT.run] at keep
    cases trailing : last.answers.isEmpty
    · left
      refine ⟨.input .extra, ?_, .input _⟩
      simp [runOutcome, StateT.run, keep, trailing, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · right
      have done_ : runOutcome s.external answers (withDriverReleaseOnReturn body) (Engine.cpuInfo P) =
          .ok ⟨.returns v, last.kernel, last.events⟩ := by
        simp [runOutcome, StateT.run, keep, trailing, bind, Except.bind, pure, Except.pure]
      cases restart : Syscalls.Errno.restartCode? v with
      | none =>
        left
        obtain ⟨next, pending, same, _⟩ := pendingSyscall?_of atCurrent lookup (phase'.trans phase)
        refine ⟨⟨.returns v, last.kernel, last.events⟩, ⟨restart, next, pending,
          same ▸ (by have h := q.not_pending found; rw [kept] at h; exact h),
          same ▸ (by have h := src.extra.prefixRest.noNotify _ _ found; rw [kept] at h; exact h)⟩, ?_⟩
        change runOutcome _ _ (withDriverReleaseOnReturn body) _ = _
        exact done_
      | some code =>
        right
        refine ⟨⟨.returns v, last.kernel, last.events⟩,
          (by change runOutcome _ _ (withDriverReleaseOnReturn body) _ = _; exact done_), ?_⟩
        obtain ⟨c0, pending0, _, entry0⟩ := pendingSyscall?_of cur found phase
        have domain := facts.fork c0 pending0 (by
          first
            | (rw [entry0]; exact number)
            | (rw [← entry0]; exact number)
            | simpa [entry0] using number)
        have alone : s.external.hasOtherTask pid1 = false := by
          unfold KernelData.hasOtherTask
          apply List.any_eq_false.mpr
          rintro ⟨other, t⟩ mem
          have hit : s.external.tasks[other]? = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
          have member : other ∈ s.external.tasks :=
            Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
          have eq : other = pid1 := by
            rcases domain.task other member with e | e
            · exact e
            · cases e
          subst eq
          simp
        have unblocked : s.external.hasUnblockedPending call.task = false := by
          simp [KernelData.hasUnblockedPending, quiet]
        simp only [Engine.completeSyscall, Rseq.guardTransition,
          Quiet.areasKept_of_source src.machine.childCalls.rseq, ite_true]
        simp (config := {decide := true}) [restart, found, phase, number, Syscalls.Fork.number,
          Syscalls.Clone.number, alone, unblocked, Quiet.SafeResult, Gap.isEnvironment]

end ProvableZdr.Gate.Proof.Extra.KernelStop
