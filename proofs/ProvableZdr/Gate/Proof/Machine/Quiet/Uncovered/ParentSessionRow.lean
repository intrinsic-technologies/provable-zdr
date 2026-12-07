import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentActivation

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept KfSigkill.ConfigFd

/-- Include the terminal FAIL header, which does not return to the record loop. -/
def sessionRow : Row := {row with live := ⟨0x40114b,0x40116a,[]⟩ :: row.live}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sessionRow_closed : sessionRow.closed = true := by
  apply Row.closed_of_live
  · decide +kernel
  · decide +kernel
  · simp only [sessionRow,row,activeRow]
    kept_spans

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
