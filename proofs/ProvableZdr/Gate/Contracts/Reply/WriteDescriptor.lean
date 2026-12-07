import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ReachedDescriptor
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.HeartbeatSocket

namespace ProvableZdr.Gate.Proof
open ProvableZdr.Gate.Contracts.Reply

theorem GateContract.reachedDescriptorAt (site : OtherWriteSite) : ReachedDescriptorAt site :=
  GateContract.reachedDescriptorAt_of_heartbeat Sub.ParkedPid1.heartbeatSocket site

end ProvableZdr.Gate.Proof
