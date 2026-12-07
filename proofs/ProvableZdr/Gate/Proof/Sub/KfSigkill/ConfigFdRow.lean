import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryRow

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Sub.Kept

/-- Between activation and record-loop reentry, keep the eight bytes containing the session fd. -/
def row : Row := { activeRow with bytes := [(0x44e010, 0x44e018)] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_closed : row.closed = true := by
  apply Row.closed_of_live
  · decide +kernel
  · decide +kernel
  · simp only [row, activeRow]
    kept_spans

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
