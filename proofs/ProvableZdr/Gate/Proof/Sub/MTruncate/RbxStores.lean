import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxRows
import ProvableZdr.Gate.Proof.Sub.Kept.Edge

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Kept

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem hand_reached : phaseRbxSlot.byHand.all ReleasePC.reached = true := by decide +kernel

private theorem hand_writes : WriteCensus.All.allEntries.all (fun row =>
    !phaseRbxSlot.byHand.contains row.1.toNat || writeOK phaseRbxSlot row.1.toNat row.2) = true := by
  decide +kernel

/-- Every phase pointer-store alternative in the provenance table now lies
outside the saved RBX word. The phase-local alternatives end at its first byte. -/
theorem rbxStores_of_table : ∀ pc ∈ phaseRbxSlot.byHand, OwnStepKeeps phaseRbxSlot pc := by
  intro pc member h s w i u es inv parts past selected site _ step
  subst pc
  have reached := List.all_eq_true.mp hand_reached _ member
  apply own_bytes_of_ok inv parts past selected reached _ step
  intro wk row
  have writes := List.all_eq_true.mp hand_writes _ row
  simpa [member] using writes

end ProvableZdr.Gate.Proof.Sub.MTruncate
