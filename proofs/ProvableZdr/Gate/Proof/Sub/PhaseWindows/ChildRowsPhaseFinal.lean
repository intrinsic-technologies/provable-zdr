import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignalsInv

/-!
# `ChildRowsPhase`

`childRowsPhase_of_init` (`ChildRowsRetry.lean`) with namespace init's empty signal table from
`InitSig.initActionsEmpty` (`Sub/MTruncate/InitSignalsInv.lean`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows

/-- PID 1's exact phase across a child's kernel work. -/
theorem childRowsPhase : ChildRowsPhase :=
  childRowsPhase_of_init (fun inv => Sub.MTruncate.InitSig.initActionsEmpty inv)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
