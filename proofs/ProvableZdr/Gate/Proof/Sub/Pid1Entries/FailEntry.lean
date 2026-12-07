import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadCrypto
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestFailure
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadFail
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsArms

namespace ProvableZdr.Gate.Proof.Pid1Entries

/-- The read and WEIGHTS arms supply their failure phases at the two FAIL headers. -/
theorem failEntrySending_of_request_load (request : RequestFailSending)
    (load : Receive.LoadFailReady) : FailEntrySending :=
  failEntrySending_holds ReadFail.readFailSending_holds request
    (weightsFailSending_holds Pid1Prov.outputSpill) load

/-- The remaining failure branch is the shared REQ/END return. -/
theorem failEntrySending_of_request (request : RequestFailSending) : FailEntrySending :=
  failEntrySending_of_request_load request loadFailReady_holds

/-- The active session has queued FAIL at every shared failure entry. -/
theorem failEntrySending_closed : FailEntrySending :=
  failEntrySending_of_request requestFailSending_holds

end ProvableZdr.Gate.Proof.Pid1Entries
