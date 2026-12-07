import ProvableZdr.Gate.Proof.Sub.ParkedPid1.DescriptorAt
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser Sub.Pid1OpenSites

/-- A skipped descriptor call preserves the table at a reached state. Its backing
comes from the machine archive ending at this particular source. -/
theorem descriptorFrame : Pid1FdsFrame := by
  intro h s w d u es inv mi step kind skipped
  exact KernelFrame.pid1Fds_frame_at inv mi
    (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)
    step kind skipped

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
