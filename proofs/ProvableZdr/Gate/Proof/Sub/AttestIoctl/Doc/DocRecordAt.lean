import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DecoderRecord
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadDecode

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open AttestIoctl.Doc

/-- At the successful ATTEST return the session sends the DOC frame whose
body and byte count the machine placed in the document buffer and RAX. -/
theorem docRecordAt : DocRecordAt :=
  docRecordAt_of_head (Head.headLegP ZdrInstance.pid1RetAlignedOwn ZdrInstance.pid1LiveFramesOwn)

end ProvableZdr.Gate.Proof.Sub.SealSite
