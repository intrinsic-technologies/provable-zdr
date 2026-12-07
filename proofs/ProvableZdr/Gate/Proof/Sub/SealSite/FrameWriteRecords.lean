import ProvableZdr.Gate.Proof.Sub.SealSite.FrameWriteCut
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FailEntry

namespace ProvableZdr.Gate.Proof.Sub.SealSite

/-- The collected-child join and the successful DOC return suffice for the frame-write source.
The invariant supplies the reply index, and the PID-1 handlers establish every FAIL entry. -/
theorem frameWriteSource_of_childJoin_doc (child : Plain.ChildJoin) (doc : DocRecordAt) :
    Cut.FrameWriteSource :=
  frameWriteSource_of_childJoin child (fun inv => inv.index) Pid1Entries.failEntrySending_closed doc

end ProvableZdr.Gate.Proof.Sub.SealSite
