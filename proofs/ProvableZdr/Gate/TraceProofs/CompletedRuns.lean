import ProvableZdr.Gate.TraceProofs.GeneratedRun
import LinuxUserProofs.Process.ProfileControls

/-! Consecutive child user instructions in the post-exec trace. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

/-- A completed generated step can be used immediately as the entry to the next
step. Linux's actual classification supplies user phase and CPL even after retries. -/
theorem paired_completed_run {tid left right j s after ev facts} {i : StepInputs}
    {jr : KernelData.UserExecution j.external tid} (found : j.external.userExecution? tid = some jr)
    (entry : ProfileEntry tid left right ⟨false,false,true⟩ facts j s)
    (hooks : ProfileStepHooks P i.tsc i.pageFaultPresent (ChildExternal tid left right facts))
    (repairs : ProfileRepairs tid left right ⟨false,false,true⟩ ⟨false,false,true⟩ facts)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent)
    (completed : Attempt.run P j jr i = .completed after) (event : after.Current_Event = .No_Event)
    (actual : Engine.step P j (.run i) = .next after ev) :
    ∃ next, ev = [] ∧ Engine.step P s (.run i) = .next next ev ∧
      SameChildStep tid left right ⟨j,.run i,after,ev⟩ ⟨s,.run i,next,ev⟩ ∧
      ProfileEntry tid left right ⟨false,false,true⟩ facts after next := by
  have ctx := congrArg (@ThreadContext.capture Unit) entry.view
  have initial : RunView tid left right j s :=
    ⟨ctx,entry.ext.sink,entry.ext.jointSelected.trans entry.ext.soloSelected.symm,entry.ext.phase,entry.ext.pages⟩
  obtain ⟨sr,soloFound⟩ := initial.caller jr
  have pair := profile_attempt jr sr entry (profileStepPair_of_hooks hooks) repairs retry
  rw [completed] at pair
  simp only [Engine.step,jr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,found,completed] at actual
  obtain rfl := (Step.Result.next.inj actual).2
  generalize ran : Attempt.run P s sr i = result at pair
  cases pair with
  | @completed _ next rel =>
    have active := run_completed_user completed
    refine ⟨next,rfl,?_,run_observation i jr sr ctx entry.ext.sink (runView_of_generated rel),?_,active.1⟩
    · simp only [Engine.step,sr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,soloFound,ran]
    · exact ⟨congrArg (fun c : X86.State Unit => {c with oracle := .ofList []}) rel.view,rel.ext,
        nofun,nofun,rel.ce,fun _ => ⟨active.2,event⟩⟩

end ProvableZdr.Gate.FrameProofs
