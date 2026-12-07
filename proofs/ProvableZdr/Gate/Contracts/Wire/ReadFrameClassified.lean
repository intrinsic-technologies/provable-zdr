import ProvableZdr.Gate.Contracts.Wire.ReadFrameEffect
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

def ReadDecision (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision) : Prop :=
  DecisionCoverage h s w d fun e => Receiving (monAt installed h).session.phase ∧
    (socketHistory installed (history h)).creations = 2 ∧
    ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ ReadKernelFrame e ∧ ReadReplyData h e c ∧
      ReadSuccessor h e w

theorem readHeaderBodyClassified {h s w d} (inv : Invariant installed h s w) (site : siteAt h s = .readFrame)
    (coverage : ReadDecision h s w d) : WirePost .readFrame h s w d := by
  have hist := nonempty_at_wire_site inv (by rw [site]; decide)
  apply DecisionCoverage.post .readFrame inv coverage
  intro u es
  dsimp only
  intro _ ⟨reading,second,c,call,pid,nr,kernel,reply,source⟩
  obtain ⟨effect,plan,silent,_⟩ := readHeaderBody inv hist site reading call pid nr second kernel reply source
  exact ⟨w,effect,.inl plan,silent⟩

end ProvableZdr.Gate.Contracts.Wire
