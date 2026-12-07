import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.Wire.AttestSubmissionHistory

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Contracts.Wire

/-- The state-local descriptor-table projection for a pending PID 1 raw ioctl,
taken from the step's own `mi.fds`. -/
def AttestNsmDescriptorProjection : Prop :=
  ∀ {s : KernelState}, Pid1Fds s → AttestNsmIoctlSlots s

/-- The descriptor field gives the NSM slots of every pending raw ioctl. -/
theorem attest_nsm_descriptor_projection : AttestNsmDescriptorProjection :=
  fun fds n => (fds.nsmIoctl (number := n)).1

end ProvableZdr.Gate.Proof
