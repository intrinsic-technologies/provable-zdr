import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.TraceProofs.ChildSem
import LinuxUserProofs.VM.Launch
import X86Proofs.Step.ReadyToStepCore

namespace ProvableZdr.Gate.Proof.Sub.KfFields.EngineCore
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- The obligations of the concrete solo image only concern its live user turns. -/
def SoloUserCore : Prop := ∀ {b req weights run loaded past solo},
  runqLaunch gateElf b req weights run loaded → AdmittedEdges loaded past solo →
  (∀ e ∈ past, Ladder.exitStatus? e.events = none) → solo.external.current = some run.tid →
  (solo.external.task? run.tid).map Task.phase = some .user → X86Proofs.ReadyToStepCore solo

/-- Every readiness field belongs to the normalized processor view at a paired user turn. -/
theorem paired {j s : KernelState} {tid left right reads facts}
    (entry : ProfileEntry tid left right reads facts j s) (core : X86Proofs.ReadyToStepCore s) :
    X86Proofs.ReadyToStepCore j := by
  have norm {k : KernelState} : X86Proofs.ReadyToStepCore k ↔
      X86Proofs.ReadyToStepCore (Generated.norm (attemptState k [])) := by
    constructor <;> intro r <;> exact ⟨r.cs,r.lma,r.cr4,r.debug,r.aet,r.event,r.active,r.sti,r.movss,
      r.singleStep,r.taskSwitch,r.breakpoint,r.busLock,r.tf,r.rf⟩
  exact norm.mpr (entry.view ▸ norm.mp core)

/-- The `RunCoreEngine` projection, conditional on readiness along concrete solo executions. -/
theorem of_solo (soloCore : SoloUserCore) {h s w i u es tid}
    (_inv : Invariant installed h s w) (src : SourceFacts h s) (selected : s.external.current = some tid)
    (child : tid ≠ pid1) (image : childExecutable s tid = some 4)
    (ran : Engine.step P s (.run i) = .next u es) : X86Proofs.ReadyToStepCore s := by
  obtain ⟨t,row,ph⟩ : ∃ t, s.external.task? tid = some t ∧ t.phase = .user := by
    cases found : s.external.userExecution? tid with
    | none => simp [Engine.step,selected,found] at ran
    | some ref =>
      refine ⟨ref.task,TaskAt.lookup ref.toTaskAt,?_⟩
      have user := ref.user
      change ref.task.phase.isUser = true at user
      cases eq : ref.task.phase <;> simp_all [Task.Phase.isUser]
  have alive : t.exitWork = none := by simp [Task.exitWork,ph]
  obtain ⟨n,q,run,joint,b,req,weights,loaded,rfl,rec,current,origin,launch⟩ :=
    src.extra.replay.locateAwake child row alive image (fun ctx parked => by simp [ph] at parked)
  obtain ⟨past,solo,walk,atCurrent⟩ := src.extra.replay.walk rec origin launch
  have source := atCurrent current
  have user : (s.external.task? run.tid).map Task.phase = some .user := by simp [row,ph]
  have entry := ChildMode.user_entry (source.context t row (.inl ph)) user
  exact paired entry (soloCore launch walk.history.admitted (source.live t row alive)
    entry.ext.soloSelected (entry.ext.phase ▸ user))

end ProvableZdr.Gate.Proof.Sub.KfFields.EngineCore
