import ProvableZdr.Gate.Proof.GateCase
import ProvableZdr.Gate.Contracts.Reply.EdgeCut

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate

/-- The PID observed on a completed call is the actor of its decision. -/
theorem call_actor {s d u es c} (seen : (Edge.mk s d u es).call = some c) :
    actor s d = some c.tid :=
  Contracts.Reply.call_actor seen

end ProvableZdr.Gate.Proof
