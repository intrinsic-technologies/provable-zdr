import ProvableZdr.Gate.Proof.Sub.EmitCuts.CallPhases
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Skeleton

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts
open Spec Spec.Gate LinuxUser

/-- The terminal cleanup source proof with only the independently supplied
input-writer close fact. The timer, repeated open and kill cases are closed. -/
theorem source_of_closeInput (close : Cleanup.C1.CloseInput)
    {h : List Edge} {s : KernelState} {w : Cursor}
    (d : Decision) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (site : gateSite h s d = .cleanup) (cut : ¬Cleanup.ReleaseTurn s d) :
    GatePost .cleanup h s w d :=
  Skeleton.source_leaf ⟨close,TruncateLoop.timerPhase,fun inv mi target site step emit issued nr =>
    (TruncateLoop.open_phase inv mi target site step emit issued nr).1⟩ d inv src net engine site cut

end ProvableZdr.Gate.Proof.Sub.EmitCuts
