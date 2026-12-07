import ProvableZdr.Gate.Proof.ReadySealCaller
import ProvableZdr.Gate.Proof.ReplySealCaller
import ProvableZdr.Gate.Proof.ReplyRegionFrames
import ProvableZdr.Gate.Proof.SealedSiteIssues

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup

/-- Both AES markers retain the dispatcher and main caller from the reached
history. REP additionally retains the seal helper's own continuation. -/
theorem seal_caller_frames (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn) :
    SealCallerFrames := by
  intro reply h s w inv sel pc
  cases reply with
  | false => exact ready_aes_caller_frames coverage machine kept inv sel pc
  | true =>
    obtain ⟨pre,call,_,v,_,src,record,stack⟩ := reply_aes_dispatcher_frame coverage machine inv sel pc
    obtain ⟨_,_,active,ip⟩ := parentInstruction_source record
    have outer := reply_region_frames (Census.switchBounds_of_coverage coverage kept machine)
      machine kept live aligned (reply_branch_caller_frames coverage machine kept) src
      ⟨_,Control.activeContext active.1 active.2,ip⟩ (by decide +kernel : inReplyRegion 0x403af3 = true)
    rw [stack]
    exact List.cons_prefix_cons.mpr ⟨rfl,outer⟩

end ProvableZdr.Gate.Proof
