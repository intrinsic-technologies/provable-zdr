import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationAt
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Sub.PhaseWindows

/-- Both saved-slot frames use the archived isolation of PID 1's pages.
Its boot case is `KernelFrame.ParentIsolation.boot` and its step is `Sub.PhaseWindows.parentIsolation_step`.
The source record supplies the prefix facts for the handler census and the signal facts for
the hidden parent's phase. -/
theorem Sub.PhaseWindows.childStepParentFrames_of_sources
    (facts : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (isolation : ParentIsolationAt) : ChildStepParentFrame' ∧ ChildStepHiddenParentFrame := by
  have prefixAt : PrefixAt := fun inv mi =>
    ⟨(facts inv).extra.prefixData mi, (facts inv).extra.noKvmDevice⟩
  have handlers : ChildHandlersReadAt := childHandlersReadAt_of_prefix prefixAt
  constructor
  · intro h w e ctx f inv mi step _ shown idle
    obtain ⟨pk, noKvm⟩ := prefixAt inv mi
    have iso := isolation inv mi
    exact childStepParentFrame_of_isolation f inv mi pk noKvm iso step shown idle
      (fun ans _ _ _ outside b read => handlers inv mi iso ans _ b outside read)
  · exact childStepHiddenParentFrame_of
      (childRowsPhase_of_init (fun inv => Sub.MTruncate.InitSig.carried inv (facts inv)))
      prefixAt isolation handlers

private theorem archivedChildStepParentFrames : ChildStepParentFrame' ∧ ChildStepHiddenParentFrame :=
  Sub.PhaseWindows.childStepParentFrames_of_sources (fun inv => inv.sourceFacts)
    (fun inv _ => inv.sourceFacts.extra.parentIsolation)

/-- A visible parent keeps its context and saved CALL slots across a child step. -/
theorem childStepParentFrame : ChildStepParentFrame' := by
  exact archivedChildStepParentFrames.1

/-- A hidden parent keeps its phase and saved CALL slots across a child decision. -/
theorem childStepHiddenParentFrame : ChildStepHiddenParentFrame := by
  exact archivedChildStepParentFrames.2

end ProvableZdr.Gate.Proof
