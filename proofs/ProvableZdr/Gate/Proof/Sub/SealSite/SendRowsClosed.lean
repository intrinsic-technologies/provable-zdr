import ProvableZdr.Gate.Proof.Sub.SealSite.SendRows
import ProvableZdr.Gate.Proof.Sub.Kept.Check

/-! The send rows pass the static check (`Row.closed`): every successor, crypto call and
census write of a live span is covered, except the body-wipe stores of `tailRow`, which are
checked by hand. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Sub.Kept

set_option maxRecDepth 100000 in
theorem sendRow_closed : sendRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tailRow_closed : tailRow.closed = true := by decide +kernel

end ProvableZdr.Gate.Proof.Sub.SealSite
