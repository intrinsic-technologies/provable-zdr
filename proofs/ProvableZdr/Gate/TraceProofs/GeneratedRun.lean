import LinuxUserProofs.Process.ProfileStepHooks
import LinuxUserProofs.Process.ProfileRepair
import ProvableZdr.Gate.TraceProofs.RunDispatch

/-! Carry the selected processor relation through the frozen child run observer. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

theorem runView_of_generated {tid left right F facts} {j s : KernelState}
    (rel : Rel (ChildExternal tid left right facts) F j s) : RunView tid left right j s :=
  ⟨congrArg (@ThreadContext.capture Unit) rel.view,rel.ext.sink,
    rel.ext.jointSelected.trans rel.ext.soloSelected.symm,rel.ext.phase,rel.ext.pages⟩

private theorem caller_space {k tid} (r : KernelData.UserExecution k tid) :
    k.currentSpace? = some r.space := by
  simp only [KernelData.currentSpace?,KernelData.currentTask?,r.selected,Option.bind_some,TaskAt.lookup r.toTaskAt]
  exact (Option.some_get r.spacePresent).symm

/-- Pair a whole attempt, including model refusal, kernel recognition of a trap,
and any number of repaired faults, using the generated source relation at the
profile bindings. Every decoded instruction uses the same theorem. -/
theorem profile_attempt {tid left right j s reads writes facts} {i : StepInputs}
    (jr : KernelData.UserExecution j.external tid) (sr : KernelData.UserExecution s.external tid)
    (entry : ProfileEntry tid left right reads facts j s)
    (pair : ProfileStepPair tid left right P i.tsc i.pageFaultPresent reads writes facts)
    (repairs : ProfileRepairs tid left right reads writes facts)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent) :
    AttemptPair (Rel (ChildExternal tid left right facts) (reads.union writes))
      (Attempt.run P j jr i) (Attempt.run P s sr i) := by
  obtain ⟨a,b,rho,ja,sb,pages⟩ := entry.ext.pages
  change j.external.currentSpace? = some a at ja
  change s.external.currentSpace? = some b at sb
  obtain rfl := Option.some.inj ((caller_space jr).symm.trans ja)
  obtain rfl := Option.some.inj ((caller_space sr).symm.trans sb)
  exact (attemptLocality_of_profile pair repairs retry).run jr sr pages
    (congrArg (fun c : X86.State Unit => c.CPL) entry.view) entry

private theorem runView_of_attempt {tid left right F facts a b}
    (attempt : AttemptPair (Rel (ChildExternal tid left right facts) F) a b) :
    AttemptPair (RunView tid left right) a b := by
  cases attempt with
  | reject => exact .reject
  | completed rel => exact .completed (runView_of_generated rel)
  | syscall rel => exact .syscall (runView_of_generated rel)
  | trap t rel => exact .trap t (runView_of_generated rel)
  | gap g => exact .gap g

/-- Apply the same paired attempt to the ordinary instruction, syscall-entry, and
trap-dispatch observers. The full external relation remains available from `profile_attempt`. -/
theorem profile_run {tid left right j s reads writes facts} {i : StepInputs}
    (jr : KernelData.UserExecution j.external tid) (sr : KernelData.UserExecution s.external tid)
    (entry : ProfileEntry tid left right reads facts j s)
    (pair : ProfileStepPair tid left right P i.tsc i.pageFaultPresent reads writes facts)
    (repairs : ProfileRepairs tid left right reads writes facts)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent) :
    AttemptPair (RunView tid left right) (Attempt.run P j jr i) (Attempt.run P s sr i) :=
  runView_of_attempt (profile_attempt jr sr entry pair repairs retry)

end ProvableZdr.Gate.FrameProofs
