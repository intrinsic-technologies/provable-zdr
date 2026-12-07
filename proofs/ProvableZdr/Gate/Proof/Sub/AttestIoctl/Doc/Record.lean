import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Arms
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Exit
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MemcpyDoc
import ProvableZdr.Gate.Proof.Sub.SealSite.FrameRecord
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser

/-- The exit walk transports the decoded document, its size, and the sending phase
from the document memcpy at 0x40309a to the successful record return. -/
theorem docRecordAt_of_call (call : DocCall) : Sub.SealSite.DocRecordAt := by
  intro h s w inv _ selected pc sign
  obtain ⟨body, carry, _, bytes, size⟩ :=
    docExitAt (memcpyDocLeg ZdrInstance.pid1RetAlignedOwn ZdrInstance.pid1LiveFramesOwn)
      call armExitsNever inv selected pc sign
  obtain ⟨next, phase⟩ := carry.sends
  exact ⟨⟨0x81, body⟩, next, phase, rfl, bytes, size⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
