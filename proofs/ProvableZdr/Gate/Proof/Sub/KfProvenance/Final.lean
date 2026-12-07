import ProvableZdr.Gate.Proof.Sub.EmitCuts.Source
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ModelWriteError
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ModelOnly

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

namespace Sub.KfProvenance

/-- The cleanup reply closes the last writer of the active attempt's input pipe. -/
theorem closeInput_reply_of_source
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) : closeInput_reply_frame :=
  reply_frame_of_model @sources (@no_model_completion @sources)

/-- The source archive supplies the full input-close contract for replies and resumes. -/
theorem closeInput_of_source
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) : Cleanup.C1.CloseInput :=
  closeInput_of_cases @sources (closeInput_reply_of_source @sources)

/-- An emitting cleanup close satisfies the input-close contract. -/
theorem closeInput : Cleanup.C1.CloseInput :=
  closeInput_of_source (fun inv => inv.sourceFacts)

end Sub.KfProvenance

/-- Every cleanup turn outside the release case satisfies the cleanup postcondition. -/
theorem terminalCleanup.notReleaseTurn_of_source (h : List Edge) (s : KernelState) (w : Cursor)
    (d : Decision) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (site : gateSite h s d = .cleanup) (cut : ¬Cleanup.ReleaseTurn s d) :
    GatePost .cleanup h s w d :=
  Sub.EmitCuts.source_of_closeInput Sub.KfProvenance.closeInput d inv src net engine site cut

end ProvableZdr.Gate.Proof
