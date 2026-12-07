import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.ReturnControl
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.EntryWire

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- The selected scalar occupies the session key slot after a valid NSM response. -/
def AttestRetainedScalar : Prop :=
  ∀ {h s w d u es c key raw doc}, AttestReturnEdge MachineInv h s w d u es c →
    raw ∈ (installed.nsm.observe ⟨s,d,u,es⟩).2 → document raw = some doc →
    (monAt installed h).session.phase = .nsm key → bytesAt u 0x451040 key

/-- The other return-refinement fields follow from the actual handler,
retry history and request encoding. -/
theorem attestRefined_of_retained (retained : AttestRetainedScalar) : AttestReturnRefinement MachineInv :=
  attest_refinement_of_origin Pid1Entries.mainStackPremises.coverage Pid1Entries.mainStackPremises.machine
    GateContract.savedEntryIssue retry_census attestRetryOrigin_proof attestIoctlNsm_proof
    (fun inv sel pc _ => AttestWalk.attest_load_143 Sub.AttestIoctl.sessionAtEncoder inv sel pc)
    Sub.Port.attest_draw_buffer attest_return_control retained

end ProvableZdr.Gate.Proof.Pid1Crypto
