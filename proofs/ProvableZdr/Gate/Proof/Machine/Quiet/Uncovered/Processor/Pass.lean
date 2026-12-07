import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.History
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineLegacyControl0
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineLegacyControl1
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineFetchMaps
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineProcessorStep

namespace ProvableZdr.Gate.Proof.QuietRest.Processor
open LinuxUser LinuxUserProofs Census.KeepsCtl Census.KeepsCtl.EngineProfile

/-- After the debug preamble, an accepted instruction preserves the processor view
in either legacy opcode map. This view includes both EFER and LSTAR. -/
theorem generatedPass : PassFrame := by
  intro tsc pf s u ready ran
  letI : X86.Machine.Bindings := profBindings tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  refine step_processor_ctl_of_fetch tsc pf s u ready ?_ ran
  intro q before _
  have fetchReady := (EngineCpu.cpuKept_of_ctlView before).ready ready
  have gd : q.DR7.GD = 0 := by rw [fetchReady.debug.value]; decide
  apply fetch_ctl_of_legacy tsc pf q gd
  · intro ip ctx v same r t run ne
    exact legacy_of_byteFrames tsc pf false (legacy0Frames tsc pf) ip ctx v t
      ((EngineCpu.cpuKept_of_ctlView same).ready fetchReady) r ne run
  · intro ip ctx v same r t run ne
    exact legacy_of_byteFrames tsc pf true (legacy1Frames tsc pf) ip ctx v t
      ((EngineCpu.cpuKept_of_ctlView same).ready fetchReady) r ne run

end ProvableZdr.Gate.Proof.QuietRest.Processor
