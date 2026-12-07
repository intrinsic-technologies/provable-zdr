import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Wire.PublicWrite
import ProvableZdr.Gate.Contracts.Wire.ReadFrameClassified
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.NotifyEdge

namespace ProvableZdr.Gate.Proof
namespace GateContract
open Spec Spec.Gate LinuxUser Contracts.Wire

/- The read-site proof supplies the accepted measured-read classifier only on
   successors that are genuinely emitting. `mi` is retained in this premise
   so the eventual MachineInv assembly can discharge copyout and socket facts
   without changing the site theorem. -/
def ReadEmissionCoverage (MachineInv : KernelState → Prop) : Prop :=
  ∀ h s w d u es, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false →
    gateSite h s d = .readFrame → Engine.step P s d = .next u es →
    Emitting h s d → ReadDecision h s w d

theorem readFrameEmission {MachineInv : KernelState → Prop}
    (coverage : ReadEmissionCoverage MachineInv) : SiteEmission MachineInv .readFrame := by
  intro h s w d u es inv mi network turn atSite step emitting
  exact readHeaderBodyClassified inv (gateSite_parent_of_ne_launch atSite (by decide))
    (coverage h s w d u es inv mi network turn atSite step emitting)

/- The measured-read proof supplies the syscall-return and socket facts.  The
   machine fields and call-site census are explicit inputs here so this
   interface remains usable while the frozen machine invariant is assembled.
   The conclusion is the concrete read edge accepted by ReadDecision. -/

/-- Handler and successor classification of a PID-1 `read` call at the read site. -/
def ReadCallOutcome : Prop :=
  ∀ h s w d u es c, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
      Receiving (monAt installed h).session.phase ∧
      (socketHistory installed (history h)).creations = 2 ∧
      ReadKernelFrame (Edge.mk s d u es) ∧
      ReadReplyData h (Edge.mk s d u es) c ∧
      ReadSuccessor h (Edge.mk s d u es) w

end GateContract
end ProvableZdr.Gate.Proof
