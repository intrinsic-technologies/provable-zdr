import ProvableZdr.Gate.Proof.Machine.Quiet.SealedAfterInduction
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames

/-! # The setup frames' footprint fact from `Quiet.FootprintFrameReached`

`SetupFrames.FootprintFrameReached` is the pipe and description projection of the
shared `Quiet.FootprintFrameReached`. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames

theorem FootprintFrameReached.of_quiet (frame : Quiet.FootprintFrameReached) :
    FootprintFrameReached :=
  fun inv step sealed free alive => (frame inv step sealed free alive).2

/-- The setup frames' footprint fact from the catalog rows. -/
theorem FootprintFrameReached.of_rows (rows : Quiet.RowFrames) : FootprintFrameReached :=
  FootprintFrameReached.of_quiet (Quiet.footprintFrameReached rows)

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
