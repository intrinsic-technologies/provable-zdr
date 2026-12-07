import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmArm
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept

/-- The current ATTEST arm, its random syscall and its four memcpy calls up to the encoder. -/
def arm : Row where
  anchors := [Span.at 0x401400]
  live := [⟨0x401408,0x401dba,[]⟩,⟨0x402d20,0x402d7e,[]⟩,⟨0x400140,0x400157,[0x401453]⟩,
    ⟨0x4067f0,0x40681e,[0x40194a]⟩,⟨0x4067f0,0x40681e,[0x401bed]⟩,
    ⟨0x4067f0,0x40681e,[0x401c08]⟩,⟨0x4067f0,0x40681e,[0x402d35]⟩]
  bytes := [(0x447a98,0x447aa0)]
  byHand := [0x406807,0x406813,0x40681c]

def route : Row := {arm with bytes := [], byHand := []}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem armClosed : arm.closed = true := by kept_closed arm
theorem routeClosed : route.closed = true := by kept_closed route

end ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmArm
