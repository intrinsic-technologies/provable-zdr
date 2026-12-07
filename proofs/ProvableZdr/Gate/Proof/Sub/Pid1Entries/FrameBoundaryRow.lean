import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.Engine

namespace ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
open Sub.Kept

/-- After the full frame has arrived, the record arms share the post-boot call spans
of the CONFIG row. The header and body loops and their two wrapper invocations precede
the anchor. The three read-wrapper invocations used by the child-output code remain live. -/
def afterRead : Row where
  anchors := [.at 0x400d10]
  live := [
    ⟨0x400014, 0x400046, []⟩,
    ⟨0x4000e0, 0x400117, []⟩,
    ⟨0x400140, 0x400157, []⟩,
    ⟨0x400200, 0x400216, []⟩,
    ⟨0x400310, 0x40032a, []⟩,
    ⟨0x4003b0, 0x4003c8, []⟩,
    ⟨0x400400, 0x400509, []⟩,
    ⟨0x400d17, 0x400d93, []⟩,
    ⟨0x400d9e, 0x400e6f, []⟩,
    ⟨0x400e7a, 0x401146, []⟩,
    ⟨0x4011a0, 0x401327, []⟩,
    ⟨0x40133a, 0x40443f, []⟩,
    ⟨0x4046bb, 0x40570e, []⟩,
    ⟨0x405734, 0x405d3c, []⟩,
    ⟨0x405d48, 0x405d86, []⟩,
    ⟨0x405e70, 0x405ffb, []⟩,
    ⟨0x406010, 0x40604a, []⟩,
    ⟨0x406060, 0x406299, []⟩,
    ⟨0x4062b0, 0x40639b, []⟩,
    ⟨0x4063b0, 0x406577, []⟩,
    ⟨0x406580, 0x4065b0, []⟩,
    ⟨0x4065d0, 0x40698e, []⟩,
    ⟨0x400047, 0x400082, [0x40003e]⟩,
    ⟨0x400280, 0x400297, [0x40041a]⟩,
    ⟨0x400260, 0x400272, [0x400446]⟩,
    ⟨0x400220, 0x400234, [0x4004c7]⟩,
    ⟨0x400160, 0x400170, [0x400d8b]⟩,
    ⟨0x400160, 0x400170, [0x400e66]⟩,
    ⟨0x400330, 0x40034b, [0x400f56]⟩,
    ⟨0x400160, 0x400170, [0x400f7d]⟩,
    ⟨0x400160, 0x400170, [0x40107b]⟩,
    ⟨0x400160, 0x400170, [0x4031e9]⟩,
    ⟨0x400220, 0x400234, [0x4032ad]⟩,
    ⟨0x400160, 0x400170, [0x403379]⟩,
    ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x400220, 0x400234, [0x4037d9]⟩,
    ⟨0x400220, 0x400234, [0x4037fd]⟩,
    ⟨0x400220, 0x400234, [0x403821]⟩,
    ⟨0x400330, 0x40034b, [0x403849]⟩,
    ⟨0x400280, 0x400297, [0x403860]⟩,
    ⟨0x400260, 0x400272, [0x403895]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩,
    ⟨0x4000c0, 0x4000d0, [0x403954]⟩,
    ⟨0x400280, 0x400297, [0x40399c]⟩,
    ⟨0x400260, 0x400272, [0x4039c2]⟩,
    ⟨0x400220, 0x400234, [0x403a28]⟩,
    ⟨0x4000c0, 0x4000d0, [0x405781]⟩
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem afterRead_closed : afterRead.closed = true := by kept_closed afterRead

theorem afterRead_holds {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    afterRead.Holds h s :=
  afterRead.holds_of_regs afterRead_closed (by simp [afterRead]) rfl (by simp [afterRead])
    inv parts past

end ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
