import ProvableZdr.Gate.Proof.Sub.SealSite.FrameWriteRecords
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainChildJoin
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocRecordAt

namespace ProvableZdr.Gate.Proof.Sub.SealSite

/-- Every frame write uses the record produced along its measured path. -/
theorem frameWriteSource : Cut.FrameWriteSource :=
  frameWriteSource_of_childJoin_doc Plain.childJoin_closed docRecordAt

end ProvableZdr.Gate.Proof.Sub.SealSite
