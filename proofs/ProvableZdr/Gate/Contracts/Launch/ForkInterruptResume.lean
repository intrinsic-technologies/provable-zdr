import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUser.Syscalls Spec Spec.Gate

private abbrev resumeBody (tid : Tid) := withDriverReleaseOnCompletion tid (resumeStep tid)

private theorem run_resume_failure {tid : Tid} {s : KernelState} {answers : List Answer} {err : Stop}
    (kind : err = .input .invalid ∨ ∃ why, err = .invariant why)
    (failed : (resumeBody tid).run ⟨s.external, answers, [], some [], Engine.cpuInfo Spec.P⟩ =
      .error err) :
    Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo Spec.P) = .error err := by
  have stopped : (growingStacks (resumeBody tid)).run
      ⟨s.external, answers, [], none, Engine.cpuInfo Spec.P⟩ = .error err := by
    unfold growingStacks
    conv => lhs; whnf
    rw [failed]
    rcases kind with rfl | ⟨_,rfl⟩ <;> rfl
  change Syscalls.run _ _ (growingStacks (resumeBody tid)) _ = _
  simp only [Syscalls.run, runOutcome, StateT.run_map, stopped]
  rfl

/-- `resumeStep` takes the interrupt decision with `readIfNext .interrupt` (lean-x86):
on a reply that starts with `.interrupt` it reads that answer and returns `true`. -/
private theorem readIfNext_interrupt (k : KernelData) (rest : List Answer) (events : List Event)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    readIfNext Answer.interrupt ⟨k, .interrupt :: rest, events, g, cpu⟩ =
      .ok (true, ⟨k, rest, events, g, cpu⟩) := by
  rfl

/-- The interrupt packet of any interruptible wait requires a pending
signal. This covers both in-place and selected-task handlers. -/
theorem quiet_interruptible_resume_reject {s : KernelState} {tid task entry reason interrupt}
    (answers : List Answer) (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry reason) (off : s.external.current ≠ some tid)
    (quiet : task.signalPending = false)
    (handler : (waitOperations tid task entry reason).interrupt = some interrupt) :
    Engine.step P s (.resume tid (.interrupt :: answers)) = .reject := by
  have cpu : (s.external.current == some tid) = false := beq_eq_false_iff_ne.mpr off
  have refused : (resumeBody tid).run ⟨s.external, .interrupt :: answers, [], some [], Engine.cpuInfo P⟩ =
      .error (.input .invalid) := by
    cases action : (waitOperations tid task entry reason).resume <;>
      simp only [resumeBody, withDriverReleaseOnCompletion, resumeStep, readAnswer, readIfNext_interrupt,
        Bool.not_true, handler, action,
        found, blocked, cpu, quiet, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        set, MonadStateOf.set, StateT.set, pure, StateT.pure, StateT.run,
        Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp_def,
        Bool.false_eq_true, Bool.not_false, Bool.and_self, List.head?_cons, bne_self_eq_false, ↓reduceIte]
  have ran := run_resume_failure (s := s) (.inl rfl) refused
  simp [Engine.step, ran, Step.Result.ofStop]

end ProvableZdr.Gate.Proof
