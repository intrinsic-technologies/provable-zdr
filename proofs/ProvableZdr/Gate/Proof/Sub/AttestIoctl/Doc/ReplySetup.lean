import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.KeyRegister
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplyEntry
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplySetupPath
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Compose

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept

/-- The first decoder CALL receives the bounded, observed ioctl response,
with its initial cursor and the registers required by the caller. -/
theorem replyAtC : ReplyAtC := by
  intro h s w inv sel pc chain
  obtain ⟨pre,more,t,v,cut,prior,active,first,stack,walk,quiet⟩ :=
    ReplySetup.reached inv sel (BitVec.eq_of_toNat_eq pc)
  have bx := KeyRegister.sessionBase prior active (by rw [first]; decide)
  obtain ⟨zero,args⟩ := ReplySetup.values walk bx inv.endpoint.refined.machine sel
  have ch' : ch <+: callSites pre := by simpa only [callSites,stack] using chain
  obtain ⟨raw,carry,bound,size,stored⟩ := replyEntry prior active first ch' zero
  exact ⟨raw,fun doc decoded => ((carry doc decoded).extend quiet).of_eq cut,
    bound,args raw bound size stored,KeyRegister.atDecoder inv sel pc,
    KeyRegister.sessionBase inv sel (by rw [pc]; decide)⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
