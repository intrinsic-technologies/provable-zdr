import ProvableZdr.Gate.Proof.Sub.Kept.FdStepCore
import ProvableZdr.Gate.Proof.Sub.Kept.FdCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.FdCallsCore
import ProvableZdr.Gate.Proof.Sub.Kept.FdCallsIssueCore
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolWire
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsRbx
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlot

/-! # `BssFdSlotsStep` from the loose stores

The loose-store premises, the crypto-output lemma and the source-facts form
`bssFdSlotsStep_src_of` are in `FdStepCore.lean`, below `Machine/Invariant.lean`; this file keeps
`bssFdSlotsStep_of`, the `MachineInv` form. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- `BssFdSlotsStep` from the loose stores and the output spill word. -/
theorem bssFdSlotsStep_of (loose : FdLooseStores) (spill : SlotCalls.OutputSpill) : BssFdSlotsStep := by
  intro h s w d u es inv _ step notWriter not293 a addr
  exact bssFdSlotsStep_src_of (FdLooseStores.src loose) spill inv inv.sourceFacts step
    notWriter not293 a addr

end Sub.Kept
end ProvableZdr.Gate.Proof
