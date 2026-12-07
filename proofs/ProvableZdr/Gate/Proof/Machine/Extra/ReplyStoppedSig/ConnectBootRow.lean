import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRows

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Sub.Kept

/-- The boot walk with the two connect functions and socket wrapper tracked
independently of their callers. This admits the saved connect PC directly. -/
def connectBootRow : Row :=
  { Sub.MTruncate.bootRow with live := [
      ⟨0x4001e0, 0x4001f5, []⟩, ⟨0x400510, 0x40055b, []⟩,
      ⟨0x4001c0, 0x4001dc, []⟩] ++ Sub.MTruncate.bootRow.live }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem connectBootRow_closed : connectBootRow.closed = true := by kept_closed connectBootRow

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
