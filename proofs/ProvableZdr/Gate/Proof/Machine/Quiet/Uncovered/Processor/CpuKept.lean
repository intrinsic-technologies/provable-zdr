import LinuxUserProofs.VM.Launch

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUserProofs

/-- The processor's facts carry from `s` to `u`. -/
structure CpuKept (s u : KernelState) : Prop where
  ready : VM.ProcessorReady s → VM.ProcessorReady u
  setup : VM.SyscallSetup s → VM.SyscallSetup u

namespace CpuKept

end CpuKept
end ProvableZdr.Gate.Proof
