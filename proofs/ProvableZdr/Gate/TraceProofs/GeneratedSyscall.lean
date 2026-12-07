import LinuxUserProofs.Generated.Child
import ProvableZdr.Gate.TraceProofs.GeneratedRun
import ProvableZdr.Gate.TraceProofs.ReplyDispatch

/-! Pair a user instruction that enters a pending syscall and keep the normalized processor. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

/-- A handler can update the selected task's fields, including its saved phase
and clear-child-TID pointer. Keeping the process, space and fault address on each
side preserves the selected child's page and allocation relation. -/
theorem childExternal_setTask {tid left right j s jt st}
    (ext : ChildExternal tid left right (RepairResources tid) j s)
    (joint : j.task? tid = some jt) (solo : s.task? tid = some st) (u v : Task)
    (jp : u.process = jt.process) (sp : v.process = st.process)
    (ja : u.space = jt.space) (sa : v.space = st.space)
    (jc : u.signalFault.cr2 = jt.signalFault.cr2) (sc : v.signalFault.cr2 = st.signalFault.cr2)
    (phase : u.phase = v.phase) :
    ChildExternal tid left right (RepairResources tid) (j.setTask tid u) (s.setTask tid v) := by
  have addr := ext.faultAddress
  simp only [joint,solo,Option.map_some,Option.some.injEq] at addr
  refine ⟨⟨ext.extra.minimum,ext.extra.guardGap,?_⟩,ext.jointSelected,ext.soloSelected,?_,?_,ext.sink,?_⟩
  · intro t w a b foundJ foundS mappedJ mappedS
    simp only [task?_setTask,ite_true,Option.some.injEq] at foundJ foundS
    subst t; subst w
    obtain ⟨privateFiles,jPages,sPages,limits⟩ := ext.extra.selected jt st a b joint solo
      (ja ▸ mappedJ) (sa ▸ mappedS)
    refine ⟨privateFiles,jPages,sPages,?_⟩
    change (j.limits? u).getD {} = (s.limits? v).getD {}
    simpa only [KernelData.limits?,jp,sp] using limits
  · simpa only [task?_setTask,ite_true,Option.map_some,Option.some.injEq] using phase
  · simp only [task?_setTask,ite_true,Option.map_some,Option.some.injEq]
    exact jc.trans (addr.trans sc.symm)
  · obtain ⟨a,b,rho,l,r,pages⟩ := ext.pages
    exact ⟨a,b,rho,(VM.currentSpace_setTask _ _ jt u ext.jointSelected joint ja).trans l,
      (VM.currentSpace_setTask _ _ st v ext.soloSelected solo sa).trans r,pages⟩

private theorem withPhase {tid left right j s jt st}
    (ext : ChildExternal tid left right (RepairResources tid) j s)
    (joint : j.task? tid = some jt) (solo : s.task? tid = some st) (p : Task.Phase) :
    ChildExternal tid left right (RepairResources tid)
      (j.setTask tid {jt with phase := p}) (s.setTask tid {st with phase := p}) :=
  childExternal_setTask ext joint solo _ _ rfl rfl rfl rfl rfl rfl rfl

/-- The effect common to entering a syscall and returning from it. -/
def PhaseFrame (tid : Tid) (left right : PipeId) (facts : KernelData → KernelData → Prop) : Prop :=
  ∀ {j s jt st}, ChildExternal tid left right facts j s → j.task? tid = some jt → s.task? tid = some st →
    ∀ p : Task.Phase, ChildExternal tid left right facts
      (j.setTask tid {jt with phase := p}) (s.setTask tid {st with phase := p})

private theorem related_enter {tid left right j s facts}
    (frame : PhaseFrame tid left right facts)
    (rel : Rel (ChildExternal tid left right facts) Flags.none j s)
    (jr : KernelData.UserExecution j.external tid) (sr : KernelData.UserExecution s.external tid) :
    Rel (ChildExternal tid left right facts) Flags.none (enteredSyscall j jr) (enteredSyscall s sr) := by
  have ctx : ThreadContext.capture j = ThreadContext.capture s := congrArg (@ThreadContext.capture Unit) rel.view
  refine ⟨rel.view,?_,nofun,nofun,rel.ce,nofun⟩
  change ChildExternal _ _ _ _ (j.external.setTask tid {jr.task with phase := .syscall ⟨ThreadContext.capture j⟩})
    (s.external.setTask tid {sr.task with phase := .syscall ⟨ThreadContext.capture s⟩})
  rw [ctx]
  exact frame rel.ext (TaskAt.lookup jr.toTaskAt) (TaskAt.lookup sr.toTaskAt) _

/-- The common Linux return path installs the saved context and restores CPL 3.
A returning handler supplies its kernel relation immediately before this update.
The CPU controls and the pending vector come from the matched syscall entry. -/
theorem profileEntry_returned {tid left right j s jk sk jt st e value}
    (prior : Rel (ChildExternal tid left right (RepairResources tid)) Flags.none j s)
    (effect : ChildExternal tid left right (RepairResources tid) jk sk)
    (joint : jk.task? tid = some jt) (solo : sk.task? tid = some st)
    (event : j.Current_Event = .No_Event) :
    ProfileEntry tid left right ⟨false,false,true⟩ (RepairResources tid)
      (replyAfter j tid jk jt e value) (replyAfter s tid sk st e value) := by
  refine ⟨⟨?_,withPhase effect joint solo .user,nofun,nofun,prior.ce,fun _ => ⟨rfl,event⟩⟩,?_⟩
  · exact congrArg (fun m : X86.State Unit => norm { (e.complete value).installUser m with oracle := .ofList [] }) prior.view
  · change ((jk.setTask tid {jt with phase := .user}).task? tid).map Task.phase = some .user
    simp only [task?_setTask,ite_true,Option.map_some]

/-- If the final generated pass enters a syscall, the actual joint decision determines
the solo decision and both saved entries. The fault-repair resource invariant spans
the kernel's update to the task table. -/
theorem paired_profile_syscall_with {tid left right j s after finish events facts} {i : StepInputs}
    {jr : KernelData.UserExecution j.external tid}
    (found : j.external.userExecution? tid = some jr)
    (entry : ProfileEntry tid left right ⟨false,false,true⟩ facts j s)
    (hooks : ProfileStepHooks P i.tsc i.pageFaultPresent (ChildExternal tid left right facts))
    (repairs : ProfileRepairs tid left right ⟨false,false,true⟩ ⟨false,false,true⟩ facts)
    (frame : PhaseFrame tid left right facts)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent)
    (kernel : Attempt.run P j jr i = .syscall after) (actual : Engine.step P j (.run i) = .next finish events) :
    ∃ next saved, events = [] ∧ Engine.step P s (.run i) = .next next events ∧
      SameChildStep tid left right ⟨j,.run i,finish,events⟩ ⟨s,.run i,next,events⟩ ∧
      (finish.external.task? tid).map Task.phase = some (.syscall saved) ∧
      (next.external.task? tid).map Task.phase = some (.syscall saved) ∧
      Rel (ChildExternal tid left right facts) Flags.none finish next := by
  have ctx := congrArg (@ThreadContext.capture Unit) entry.view
  have initial : RunView tid left right j s :=
    ⟨ctx,entry.ext.sink,entry.ext.jointSelected.trans entry.ext.soloSelected.symm,entry.ext.phase,entry.ext.pages⟩
  obtain ⟨sr,soloFound⟩ := initial.caller jr
  have pair := profile_attempt jr sr entry (profileStepPair_of_hooks hooks) repairs retry
  rw [kernel] at pair
  simp only [Engine.step,jr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,found,kernel] at actual
  cases caller : after.external.userExecution? tid with
  | none => rw [caller] at actual; contradiction
  | some jref =>
    rw [caller] at actual
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj actual
    generalize ran : Attempt.run P s sr i = result at pair
    cases pair with
    | @syscall _ u rel =>
      have post := runView_of_generated rel
      obtain ⟨sref,accepted⟩ := post.caller jref
      have entered := related_enter frame rel jref sref
      have pending : ((enteredSyscall after jref).external.task? tid).map Task.phase =
          some (.syscall ⟨ThreadContext.capture after⟩) := by
        simp [enteredSyscall,task?_setTask]
      refine ⟨enteredSyscall u sref,⟨ThreadContext.capture after⟩,rfl,?_,
        run_observation i jr sr ctx entry.ext.sink (post.enter jref sref),pending,entered.ext.phase.symm.trans pending,entered⟩
      simp only [Engine.step,sr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,soloFound,ran,accepted]
      rfl

end ProvableZdr.Gate.FrameProofs
