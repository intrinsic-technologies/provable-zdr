import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Compose
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMax
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Record
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.OuterMap
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.InnerMap
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.AttestationKey
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentKey
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentSlice
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplySetup
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrMax
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc

/-- At the memcpy CALL, the byte-string slice in the observed reply is the
reference parser's document and the monitor is sending its frame. -/
theorem docCall_of_decoder (head : MapMaxDraft.HeadLegP) : DocCall :=
  docCall replyAtC
    (MapMaxDraft.mapMaxLegP ZdrInstance.pid1RetAlignedOwn ZdrInstance.pid1LiveFramesOwn head)
    (tstrLegP ZdrInstance.pid1RetAlignedOwn ZdrInstance.pid1LiveFramesOwn head)
    (bstrMaxLegP head) OuterMap.segment AttestationKey.segment InnerMap.segment DocumentKey.segment
    DocumentSlice.segment

theorem docRecordAt_of_head (head : MapMaxDraft.HeadLegP) : Sub.SealSite.DocRecordAt :=
  docRecordAt_of_call (docCall_of_decoder head)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
