import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.MTruncate.Routed
import ProvableZdr.Gate.Proof.Machine.Invariant

/-! G5 from the invariant alone (`inv.sourceFacts`), after the induction, and `childPresentRouted`
with it plugged in. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser

/-- G5 at any state of the induction. -/
theorem InitSig.of_inv {h s w} (inv : Invariant installed h s w) : InitSig.InitSignalsEmpty s :=
  InitSig.carried inv inv.sourceFacts

/-- The `initEmpty` premise of `childPresentRouted` and `childSurvivesEdge`. -/
theorem InitSig.initActionsEmpty {h s w} (inv : Invariant installed h s w) :
    Survive.InitActionsEmpty s.external :=
  InitSig.of_inv inv

end ProvableZdr.Gate.Proof.Sub.MTruncate
