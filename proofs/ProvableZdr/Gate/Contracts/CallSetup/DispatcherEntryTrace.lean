import ProvableZdr.Gate.Contracts.CallSetup.DispatcherBackward
import ProvableZdr.Gate.Contracts.CallSetup.IndexedArrival
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

/-- An actual selected parent step at one of the five release indexed JMPs.
The bound is on the value in the source register for that specific table. -/
def boundedIndexedRun (e : Edge) : Prop :=
  ∃ i j, e.decision = .run i ∧ gateUser e.before ∧ e.before.RIP = GateJumpTable.pc j ∧
    (j.index e.before).toNat < j.count

end ProvableZdr.Gate.Proof.CallSetup
