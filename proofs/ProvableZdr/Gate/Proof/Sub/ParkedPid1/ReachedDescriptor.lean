import ProvableZdr.Gate.Proof.Sub.ParkedPid1.WeightsModelLoad
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.StdinPipeLoad

namespace ProvableZdr.Gate.Proof
open Contracts.Reply Sub.ParkedPid1

/-- The alternate write callers resolve to their required descriptors as soon as
the boot heartbeat's connected socket is available. -/
theorem GateContract.reachedDescriptorAt_of_heartbeat (heartbeat : HeartbeatSocket)
    (site : OtherWriteSite) : ReachedDescriptorAt site :=
  reachedDescriptorAt_of descriptorFrame weightsModelLoad stdinPipeLoad heartbeat site

end ProvableZdr.Gate.Proof
