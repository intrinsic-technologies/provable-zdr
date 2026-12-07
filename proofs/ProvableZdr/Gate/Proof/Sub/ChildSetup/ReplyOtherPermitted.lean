import ProvableZdr.Gate.Proof.Sub.ParkedPid1.CallerDescriptor

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOther
open Spec Spec.Gate LinuxUser

/-- Resolve an off-site write from the descriptors archived at this source.
This is also available to the File7 proof inside the history induction. -/
theorem writesAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    CallPolicy.ReplyWriteAt s := by
  intro answers u es c f seen scalar gate zero opened
  exact replyOther_of_descriptor Sub.ParkedPid1.callerDescriptor inv src seen scalar gate zero opened

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOther
