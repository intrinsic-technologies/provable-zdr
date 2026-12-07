import ProvableZdr.Gate.Contracts.Reply.Classified
import ProvableZdr.Gate.Proof.NotifyEdge
import LinuxUserProofs.Step.Execution
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Machine.Defs
import X86Proofs.Refine.Regions

/-!
# One emission theorem for the four writing sites

READY, REP, DOC and FAIL all emit through the same scalar write wrapper. An
emitting edge at any of them is discharged by `Contracts.Reply.classified_send`
once it is known to be a PID-1 write call whose handler outcome is classified.
The two remaining inputs are:

* `WriteEmittingCall` (measured-write classifier): every emitting
  accepted edge at a writing site is a PID-1 call of syscall 1;
* `WriteCallOutcome` (handler classification): for
  that call, every `PendingSend` reading of the invariant yields a `WriteOutcome`.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection
open Contracts.Wire

theorem Site.writes_ne_launch {site : Site} (writes : site.writes) : site ≠ .launch := by
  intro launch
  subst launch
  simp [Site.writes] at writes

end ProvableZdr.Gate.Proof
