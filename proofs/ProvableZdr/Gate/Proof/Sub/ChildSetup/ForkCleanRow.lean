import ProvableZdr.Gate.Proof.Sub.Kept.Closed

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup Census Sub.Kept

/-- A completed allocation returns to one of the three result tests. The
success exits and the preparation clock return are the entries back to this row. -/
def beforeFirst : Row where
  anchors := [.at 0x400000,.at 0x4036e0,.at 0x402c27,.at 0x402c3c,.at 0x402c4d]
  live := [⟨0x400001,0x400116,[]⟩,⟨0x400118,0x40030f,[]⟩,⟨0x40032b,0x402c1a,[]⟩,
    ⟨0x402c28,0x402c32,[]⟩,⟨0x402c3d,0x402c43,[]⟩,⟨0x402c4e,0x4036aa,[]⟩,
    ⟨0x4036e1,0x406fff,[]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem beforeFirst_closed : beforeFirst.closed = true := by kept_closed beforeFirst

end ProvableZdr.Gate.Proof.Sub.ChildSetup
