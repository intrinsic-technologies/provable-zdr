import ProvableZdr.Gate.Contracts.Cleanup.Sleep
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Proof.Cleanup
open LinuxUser LinuxUser.Syscalls Spec Spec.Gate

/-- The default unblocked SIGCHLD disposition needs no allocation, queues no
signal to PID 1, and leaves the zombie available to wait4. -/
theorem default_sigchld_quiet {k : KernelData} {pid : ProcessId} {child parent : Process}
    {task : Task} (childAt : k.process? pid = some child) (owner : child.parentThread = some pid1)
    (found : k.task? pid1 = some task) (parentAt : k.process? task.process = some parent)
    (defaultAction : parent.action Signal.SIGCHLD = {})
    (unblocked : Signal.member task.blockedSignals Signal.SIGCHLD = false) :
    k.prepareParentNotification pid = .ok (k,false) := by
  simp [KernelData.prepareParentNotification, childAt, owner, found, parentAt,
    defaultAction, unblocked]
  split <;> rfl

private abbrev pid1ResumeBody := withDriverReleaseOnCompletion pid1 (resumeStep pid1)

private theorem run_resume_failure {s : KernelState} {answers : List Answer} {err : Stop}
    (kind : err = .input .invalid ∨ ∃ why, err = .invariant why)
    (failed : pid1ResumeBody.run ⟨s.external, answers, [], some [], Engine.cpuInfo Spec.P⟩ =
      .error err) :
    Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo Spec.P) = .error err := by
  have stopped : (growingStacks pid1ResumeBody).run
      ⟨s.external, answers, [], none, Engine.cpuInfo Spec.P⟩ = .error err := by
    unfold growingStacks
    conv => lhs; whnf
    rw [failed]
    rcases kind with rfl | ⟨_,rfl⟩ <;> rfl
  change Syscalls.run _ _ (growingStacks pid1ResumeBody) _ = _
  simp only [Syscalls.run, runOutcome, StateT.run_map, stopped]
  rfl

/-- `resumeStep` takes the interrupt decision with `readIfNext .interrupt` (lean-x86):
on a reply that starts with `.interrupt` it reads that answer and returns `true`. -/
private theorem readIfNext_interrupt (k : KernelData) (rest : List Answer) (events : List Event)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    readIfNext Answer.interrupt ⟨k, .interrupt :: rest, events, g, cpu⟩ =
      .ok (true, ⟨k, rest, events, g, cpu⟩) := by
  rfl

/-- A quiet PID 1 blocked in either clock_nanosleep mode cannot take the
interrupt decision. This is the engine result for an arbitrary answer suffix. -/
theorem pid1_nanosleep_reject_interrupt {s : KernelState} {task : Task}
    {entry : SyscallEntry} {timer : Sleep} (answers : List Answer)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep timer))
    (offCPU : s.external.current ≠ some pid1) (quiet : task.signalPending = false) :
    Engine.step Spec.P s (.resume pid1 (.interrupt :: answers)) = .reject := by
  have refused : pid1ResumeBody.run ⟨s.external, .interrupt :: answers, [], some [], Engine.cpuInfo Spec.P⟩ =
      .error (.input .invalid) := by
    have cpu : (s.external.current == some pid1) = false := beq_eq_false_iff_ne.mpr offCPU
    simp only [pid1ResumeBody, withDriverReleaseOnCompletion, resumeStep, waitOperations, readAnswer,
      readIfNext_interrupt, Bool.not_true, found, blocked, cpu, quiet, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      set, MonadStateOf.set, StateT.set, pure, StateT.pure, StateT.run,
      Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp_def,
      Bool.false_eq_true, Bool.not_false, Bool.and_self, List.head?_cons, bne_self_eq_false,
      ↓reduceIte]
  have ran := run_resume_failure (s := s) (.inl rfl) refused
  simp [Engine.step, ran, Step.Result.ofStop]

/-- The final pause has no expiry or other ordinary wake. Every resume packet
is rejected while the descheduled PID 1 has no signal pending. -/
theorem pid1_pause_reject_resume {s : KernelState} {task : Task} {entry : SyscallEntry}
    (answers : List Answer) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry .pause) (offCPU : s.external.current ≠ some pid1)
    (quiet : task.signalPending = false) : Engine.step Spec.P s (.resume pid1 answers) = .reject := by
  have cpu := beq_eq_false_iff_ne.mpr offCPU
  have refused : pid1ResumeBody.run ⟨s.external, answers, [], some [], Engine.cpuInfo Spec.P⟩ =
      .error (.input .invalid) := by
    simp only [pid1ResumeBody, withDriverReleaseOnCompletion, resumeStep, waitOperations,
      found, blocked, cpu, quiet, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, StateT.run, Except.bind, Except.pure, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Function.comp_def, Bool.false_eq_true, Bool.not_false,
      Bool.and_self, ↓reduceIte]
  have ran := run_resume_failure (s := s) (.inl rfl) refused
  simp [Engine.step, ran, Step.Result.ofStop]

end ProvableZdr.Gate.Proof.Cleanup
