import ProvableZdr.Gate.Contracts.Receive.AttestIoctlReturnState
import ProvableZdr.Gate.Proof.AttestSessionCut
import ProvableZdr.Gate.Proof.AttestMonitorPremises
import ProvableZdr.Gate.Contracts.Wire.AttestSessionPending
import ProvableZdr.Gate.Contracts.Wire.AttestReturnPC
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.ReplyCut
import ProvableZdr.Gate.Proof.AttestIoctlCompletion
import ProvableZdr.Gate.Proof.AttestReturnPremises

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- Construct the machine cuts at both ATTEST return PCs. The ioctl needs
its raw header history. The request contents and the P-256 computation
are used separately by the NSM correctness endpoint. -/
theorem attest_cuts_of_header (issued : SavedEntryIssue) (census : AttestSiteSteps MachineInv) (phase : AttestReturnPhase MachineInv)
    (header : ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 16 → AttestIoctlHistory h s)
    (drawLow : ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 318 →
      ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none) : AttestReturnCuts MachineInv := by
  intro h s w d u es c edge
  have finish (reply : ∃ answers, d = .reply answers)
      (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none) :
      MachineCuts installed (h ++ [⟨s,d,u,es⟩]) u w := by
    obtain ⟨answers,rfl⟩ := reply
    have parent := attest_actor edge.site c.tid (call_actor edge.call)
    obtain ⟨active,pc⟩ := attest_handler_return_pc edge.inv edge.machine edge.step edge.call parent edge.number
    have cut : ReturningCut u (if c.nr = 16 then 0x4000f8 else 0x400157) (u.regValue .rax) := .live active pc rfl
    apply returning_machine_cuts cut _ (attest_pending_of_phase census phase edge) low
    split <;> decide +kernel
  rcases edge.number with ioctl | draw
  · have trace := header edge ioctl
    obtain ⟨answers,reply,_⟩ := Receive.attest_history_submitted_driver edge ioctl trace
    exact finish ⟨answers,reply⟩ (Receive.attest_ioctl_low_pages edge ioctl trace)
  · have parent := attest_actor edge.site c.tid (call_actor edge.call)
    obtain ⟨decision,_⟩ := Receive.attest_draw_reply_active issued edge.inv edge.machine edge.step edge.call parent draw
    exact finish decision (drawLow edge draw)

end ProvableZdr.Gate.Proof
