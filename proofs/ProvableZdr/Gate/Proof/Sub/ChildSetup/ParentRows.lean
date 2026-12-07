import ProvableZdr.Gate.Proof.Sub.SealSite.ChildParentRetry
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentRetry

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate

/-- PID 1 never installs a new child context during a retry. Its wait4 may
rewrite the reason for another wait while keeping the original saved entry. -/
def exactObservations (s : KernelState) (tid : Tid) : ParentRows.Observations where
  context c := taskResume? s tid = some (contextView c)
  entry e := taskResume? s tid = some (entryView e)
  interrupted e _ := taskResume? s tid = some (entryView e)

theorem exactObservations_start (s : KernelState) (tid : Tid) :
    ParentRows.Rows (exactObservations s tid) tid s.external := by
  intro t found
  cases ph : t.phase <;> simp [exactObservations,ParentRows.Observations.phase,taskResume?,found,ph,contextView,entryView]

theorem exactObservations_target {s u : KernelState} {tid t r} (row : u.external.task? tid = some t)
    (stored : ParentRows.Rows (exactObservations s tid) tid u.external)
    (live : t.phase = .user → u.external.current = some tid → taskResume? s tid = some (contextView (Machine.ThreadContext.capture u)))
    (shown : taskResume? u tid = some r) : taskResume? s tid = some r := by
  have prior := stored t row
  cases ph : t.phase <;>
    simp only [ParentRows.Observations.phase,exactObservations,taskResume?,row,Option.bind_eq_bind,Option.bind_some,ph,Option.some.injEq] at prior shown
  all_goals first | (subst r; exact prior) | (cases shown) | skip
  split at shown <;> try contradiction
  cases shown
  exact live ph (by simpa only [beq_iff_eq] using (by assumption : (u.external.current == some tid) = true))

theorem resume_parent_context {s u : KernelState} {tid a es r} (mi : MachineInv s) (other : tid ≠ pid1)
    (step : Engine.step P s (.resume pid1 a) = .next u es) (shown : taskResume? u tid = some r) :
    taskResume? s tid = some r := by
  obtain ⟨t,hit⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) shown
  obtain ⟨_,_,_,_,_,_,_,_,_,trace,_,_⟩ := (KernelFrame.resume mi step).trace
  have saved := ParentRows.stored_parent_resume mi other (exactObservations_start s tid) step
  refine exactObservations_target hit saved (fun user cur => ?_) shown
  obtain ⟨before,was,_,phase,_⟩ := trace.tasks tid t hit
  obtain ⟨_,_,replaced⟩ := Resume.resume_cases step
  have cap : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := replaced ▸ rfl
  simp [taskResume?,was,phase user,trace.current tid cur,contextView,cap]

/-- A parent's call or retry can change its own task while leaving the child's
actual saved registers, readable bytes, and setup channels unchanged. -/
theorem holds_parent {s u : KernelState} {tid p ph} (old : Holds rules tid p ph s)
    (arm : (∃ j, ph = .setup j) ∨ (∃ j, ph = .reporter j))
    (waits : childExecutable u tid ≠ some 4 → BlockedAt u tid p)
    (prior : ∀ r, taskResume? u tid = some r → taskResume? s tid = some r)
    (bytes : ∀ a, taskByte u tid a = taskByte s tid a)
    (resources : ∀ j, SetupTable s tid j → SetupChannels s tid p j → SetupTable u tid j ∧ SetupChannels u tid p j) :
    Holds rules tid p ph u := by
  have setup {j} (old : SetupRow s tid p j) : SetupRow u tid p j := by
    intro r shown
    have was := prior r shown
    obtain ⟨table,channels⟩ := resources _ (old r was).1 (SetupChannels.of_row old was)
    exact ⟨table,by simpa only [ArmPosition,ArmRegs.holds,InRegion,taskBytes,bytes] using (old r was).2.1,
      channels.cwd,channels.input,channels.output,channels.status,channels.flag⟩
  rcases arm with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨⟨fun r shown => by simpa only [ArmRegs.holds,InRegion,taskBytes,bytes] using old.1.1 r (prior r shown),waits⟩,setup old.2⟩
  · have load : ReporterLoad u tid p := fun r shown => by
      simpa only [taskBytes,bytes] using old.2.2 r (prior r shown)
    exact ⟨⟨⟨fun r shown => by simpa only [InRegion,taskBytes,bytes] using old.1.1.1 r (prior r shown),load⟩,waits⟩,setup old.2.1,load⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
