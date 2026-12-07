import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Controls
import LinuxUserProofs.VM.Launch
import ProvableZdr.Gate.Proof.Sub.GenModel.TrapContext
import ProvableZdr.Gate.Proof.Sub.GenModel.UserStep
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildMarkerRetry
import ProvableZdr.Gate.Proof.Sub.KfFields.EngineRunCore
import ProvableZdr.Gate.Proof.Sub.GenModel.SoloCore

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs EngineProjection Extra.EngineReplay

/-- A selected pre-exec child runs from the gate setup or reporter path of its own fork. -/
theorem preExec_run_core : RunCoreChild := by
  intro h s w i u es tid inv src current child gate run
  obtain ⟨owner,_⟩ := Sub.GenModel.run_userExecution current run
  let noGrowth : Sub.ExecIsolation.ExecReplyPathProof.ExecNoGrowth := Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  have reporter : Extra.ChildTrack.ReporterWalkFrame h s := Sub.SealSite.ChildGate.reporterWalk inv src Sub.SealSite.ChildGate.forkSpill
    Sub.SealSite.ChildGate.forkEngine noGrowth Sub.SealSite.ChildGate.outsideKept Sub.SealSite.ChildGate.markerRetry
  have operands : Extra.ChildTrack.PreExecRunOperands h s := Extra.ChildTrack.preExecRunOperands_of_reporter inv src Sub.SealSite.ChildGate.forkSpill
    Sub.SealSite.ChildGate.forkEngine noGrowth Sub.SealSite.ChildGate.outsideKept reporter
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  letI := Attempt.translation true
  letI := Attempt.delivery
  letI := LinuxUserProofs.memoryModel 0 true
  exact ReadyToStep.readyToStepCore ((operands child owner gate).2.1 {})

/-- A previous state had the engine selected and admitted a user instruction
before its processor satisfied the engine readiness contract. -/
def EngineCoreGap (h : List Edge) : Prop :=
  ∃ e ∈ h, ∃ tid, e.before.external.current = some tid ∧ tid ≠ pid1 ∧
    childExecutable e.before tid = some 4 ∧
    (∃ i v es, Engine.step P e.before (.run i) = .next v es) ∧ ¬ ReadyToStepCore e.before

/-- All kernel decisions and pre-exec instructions preserve the loader's host controls.
Only readiness of a selected engine at an earlier instruction source is needed. -/
theorem controls_of_history {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ¬ EngineCoreGap h → ∀ template : Machine.ThreadContext, HostControls template s (Machine.initialState P {}) := by
  apply SourceFacts.carried (X := fun h s => ¬ EngineCoreGap h →
    ∀ template : Machine.ThreadContext, HostControls template s (Machine.initialState P {})) _ _ inv src
  · exact fun _ loaded _ _ => Controls.boot loaded
  · intro h s w d u es prior facts old step clear template
    have start := old (fun ⟨e,mem,rest⟩ => clear ⟨e,List.mem_append_left _ mem,rest⟩) template
    refine (Controls.step Sub.GenModel.userStepControls Sub.GenModel.trapRetryCore_proved facts.machine start ?_ step).trans start
    intro i v events ran
    obtain ⟨tid,current⟩ := run_current ran
    by_cases child : tid = pid1
    · exact Sub.GenModel.runCorePid1_proved prior (child ▸ current) ran
    by_cases engine : childExecutable s tid = some 4
    · exact Classical.byContradiction fun bad => clear ⟨⟨s,d,u,es⟩,by simp,tid,current,child,engine,⟨i,v,events,ran⟩,bad⟩
    · exact preExec_run_core prior facts current child engine ran

private theorem ready_of_controls {s : KernelState} {template} (same : HostControls template s (Machine.initialState P {})) :
    VM.ProcessorReady s ∧ VM.SyscallSetup s := by
  have proj {α : Sort _} (f : X86.State Unit → α) := congrArg f same
  have cr0 : s.CR0 = VM.environmentState.CR0 := proj (·.CR0)
  have cr4 : s.CR4 = VM.environmentState.CR4 := proj (·.CR4)
  have efer : s.IA32_EFER = VM.environmentState.IA32_EFER := proj (·.IA32_EFER)
  have dr7 : s.DR7 = VM.environmentState.DR7 := proj (·.DR7)
  have cpu := VM.processorReady_environment
  have features : @DecoderFeatures (Platform.Profile.bindings 0) KernelData s := by
    refine @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData VM.environmentState s ?_ cpu.features
    exact ⟨proj (·.XCR0),cr0,cr4,proj (·.IA32_PAT),proj (·.IA32_MTRR_DEF_TYPE),proj (·.MTRR_Fixed),
      proj (·.MTRR_Base),proj (·.MTRR_Mask),proj (·.IA32_SMRR_PHYSBASE),proj (·.IA32_SMRR_PHYSMASK),proj (·.«SMM::In_SMM»)⟩
  refine ⟨⟨efer ▸ cpu.efer,cr4 ▸ cpu.cr4,dr7 ▸ cpu.debug,?_,?_,?_,?_,features,
    cr0.trans cpu.cr0Value,cr4.trans cpu.cr4Value,?_⟩,?_,?_⟩
  · exact (proj (·.AET_EVENT_CTRL.ENABLE)).trans cpu.aet
  · exact (proj (·.Current_Event)).trans cpu.event
  · exact (proj (·.Thread_Status)).trans cpu.active
  · exact (proj (·.«MSRLIST::In_Process»)).trans cpu.msr
  · exact (proj (fun x => Machine.Platform.supported {x with CPL := 3})).trans cpu.supported
  · exact (proj (·.IA32_LSTAR)).trans VM.syscallSetup_environment.lstar
  · exact (proj (·.IA32_EFER.SCE)).trans VM.syscallSetup_environment.sce

/-- The scheduler installs user registers while preserving the processor's own
controls, including both halves of the syscall setup. -/
theorem schedule_ready_of_history {h s w u tid es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.schedule tid) = .next u es)
    (clear : ¬ EngineCoreGap h) : VM.ProcessorReady u ∧ VM.SyscallSetup u :=
  let template := Machine.ThreadContext.capture s
  let ready := Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions
  ready_of_controls ((Controls.schedule (template := template) ready step).trans (controls_of_history inv src clear template))

end ProvableZdr.Gate.Proof.QuietRest
