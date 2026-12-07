import ProvableZdr.Gate.Contracts.CallSetup.PathInterior

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- Positions starting in block zero and ending at the wrapper's syscall.
Used both for the full assembly prelude and the wait4 suffix. -/
def wrapperPath (entry : VM.Entry KernelData) (offset steps : Nat) : InstructionPath :=
  ⟨fun j => entry.place.pc entry.fn.code (entry.fn.code.firsts.get 0 + offset + j),steps⟩

set_option maxRecDepth 8192

theorem ioctl_wrapper_protected : ProtectedInterior (wrapperPath ⟨Img.Fn.f_4000e0.fn,Img.place_f_4000e0⟩ 0 6) := by
  unfold ProtectedInterior
  decide +kernel

end ProvableZdr.Gate.Proof.CallSetup
