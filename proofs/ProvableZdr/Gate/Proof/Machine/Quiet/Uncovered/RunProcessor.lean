import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.Pass
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.History

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.EngineReplay Census.KeepsCtl

private theorem processor_step {s u : KernelState} {d es} (mi : MachineInv s)
    (old : VM.ProcessorReady s ∧ VM.SyscallSetup s) (step : Engine.step P s d = .next u es) :
    VM.ProcessorReady u ∧ VM.SyscallSetup u := by
  have same : ctlView u = ctlView s := by
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.History
        ProvableZdr.Gate.Proof.QuietRest.Processor.runView) Processor.generatedPass mi old.1 step
    · have host := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.History
        ProvableZdr.Gate.Proof.QuietRest.Processor.kernelDecision) mi (fun i eq => run ⟨i,eq⟩) step
      exact congrArg (fun cpu : X86.State Unit => ctlView cpu) host
  have kept := EngineCpu.cpuKept_of_ctlView same
  exact ⟨kept.ready old.1,kept.setup old.2⟩

/-- The loader establishes both processor contracts. The concrete instruction and
kernel frames carry them through the archive and the final accepted edge. -/
theorem processor_after {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) : VM.ProcessorReady u ∧ VM.SyscallSetup u := by
  apply processor_step src.machine _ step
  apply SourceFacts.carried (X := fun _ s => VM.ProcessorReady s ∧ VM.SyscallSetup s) _ _ inv src
  · intro b start _ loaded
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.RestHostControls
      ProvableZdr.Gate.Proof.QuietRest.ready_of_controls) (Controls.boot (template := Machine.ThreadContext.capture start) loaded)
  · intro h s w d u es _ facts old ran
    exact processor_step facts.machine old ran

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
