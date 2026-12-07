import ProvableZdr.Gate.Proof.Machine.Cut.RestSources
import ProvableZdr.Gate.Proof.Sub.SealSite.FrameWrite
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuter
import ProvableZdr.Gate.Proof.Sub.SealSite.AttestRequestSite
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSaved
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsArms
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Contracts.Receive.LoadKeyLink

namespace ProvableZdr.Gate.Proof.Sub.SealSite

/-- The five frame-write predecessors, given the collected-child join, the cursor
index, and the record arm's FAIL and DOC observations. -/
theorem frameWriteSource_of_childJoin (child : Plain.ChildJoin)
    (indices : ∀ {h s w}, Invariant installed h s w → Pid1Entries.Reply.ReplyIndex installed h w)
    (fail : FailEntrySending) (doc : DocRecordAt) : Cut.FrameWriteSource :=
  frame_write_source (Kept.SaveCalls.phaseSaveApart_of Pid1Prov.outputSpill)
    Kept.reply_return_origin Kept.reply_no_fail_exit Coverage.gateTransferCoverage_local reached_machineInv
    (fun inv => inv.extra.pid1Frames.2.2.2.2.1) (fun inv => KfSigkill.SealRestore.header inv inv.sourceFacts)
    (Plain.replyPlaintext_of_childJoin Pid1Prov.outputSpill indices child)
    (Receive.nsm_reply_site_of_ctx (fun inv => inv.sourceFacts.machine.pid1Ctx)) attestRequestSite
    Crypto.LateCalls.gcmSeal fail
    (Pid1Entries.readyRecordAt_bitvec
      (Pid1Entries.readyRecordAt_holds (Pid1Entries.readyCallSending_holds Pid1Prov.outputSpill))) doc

end ProvableZdr.Gate.Proof.Sub.SealSite
