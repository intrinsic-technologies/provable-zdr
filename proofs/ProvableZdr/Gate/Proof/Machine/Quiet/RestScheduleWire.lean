import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSessionPeer
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.SwitchInSafe

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser

/-- Switching PID 1 back in restores the parked wire. At each intervening reply or
resume, the source archive supplies the backing for that particular descriptor step. -/
theorem wire_schedule_of_history {h s w tid u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ [])
    (step : Engine.step P s (.schedule tid) = .next u es)
    (quiet : NoEmission h s (.schedule tid) u es) :
    WireRefinement installed (h ++ [⟨s,.schedule tid,u,es⟩]) u w := by
  apply wire_schedule inv src.machine hist step quiet
  rintro ⟨same, off⟩
  cases same
  apply Sub.ParkedPid1.switchIn_wire_of_source inv src hist step quiet off _ Sub.ParkedPid1.parkedSessionPeer
  intro pre before cursor d after events prior facts accepted kind skipped
  exact KernelFrame.pid1Fds_frame_at prior facts.machine
    (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior facts.prefixMachine)
    accepted kind skipped

end ProvableZdr.Gate.Proof.QuietRest
