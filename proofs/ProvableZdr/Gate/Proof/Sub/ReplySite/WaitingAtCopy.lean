import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser

/-- The reference phase at the BSS-to-stack copy in the REP pacing loop. -/
def WaitingAtCopy : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400f2f →
    siteAt h s = .reply → ∃ k i due f, (monAt installed h).session.phase = .waitingToReply k i due f

end ProvableZdr.Gate.Proof.Sub.ReplySite
