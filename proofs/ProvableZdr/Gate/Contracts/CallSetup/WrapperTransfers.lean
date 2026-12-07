import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.WrapperInteriors

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- Protect the actual NSM header caller, including its final ioctl CALL,
using the common reached transfer classification. -/
theorem ioctl_caller_of_transfers (coverage : GateTransferCoverage) :
    NoExceptionalIncoming ioctlCallBlock.path :=
  NoExceptionalIncoming.of_transfers ioctl_caller_protected (by decide +kernel) coverage

theorem ioctl_wrapper_of_transfers (coverage : GateTransferCoverage) :
    NoExceptionalIncoming (wrapperPath ⟨Img.Fn.f_4000e0.fn,Img.place_f_4000e0⟩ 0 6) :=
  NoExceptionalIncoming.of_transfers ioctl_wrapper_protected (by decide +kernel) coverage

end ProvableZdr.Gate.Proof.CallSetup
