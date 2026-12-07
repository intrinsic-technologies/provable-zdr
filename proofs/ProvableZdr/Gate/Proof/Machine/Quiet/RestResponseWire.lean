import ProvableZdr.Gate.Proof.Machine.Quiet.RestKeyFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReadWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWritePath
import ProvableZdr.Gate.Proof.Machine.Quiet.RestForkWire
import ProvableZdr.Gate.Proof.Files.ResumeSource

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser

/-- Quiet replies and retries preserve the entire wire refinement. The decision
and the selected or blocked task identify the observed call. -/
theorem wire_response {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (kpc : CurrentKernelPc s) (hist : h ≠ []) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (response : (∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  by_cases peer : PeerDecision s d
  · exact wire_peer_response inv src kpc hist step quiet response peer
  obtain ⟨c,call,pid⟩ : ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 := by
    rcases response with ⟨a,rfl⟩ | ⟨tid,a,rfl⟩
    · have cur : s.external.current = some pid1 := Classical.byContradiction peer
      cases pending : s.external.pendingSyscall? pid1 with
      | none => rw [reply_rejected_of_settled cur src.machine.pid1.settled pending] at step; contradiction
      | some ref => simp [Edge.call,cur,pending]
    · have who : tid = pid1 := Classical.byContradiction peer
      subst tid
      obtain ⟨t,en,wait,found,blocked,_⟩ := Files.resumed_blocked_task step
      simp [Edge.call,found,blocked]
  by_cases rd : siteAt h s = .readFrame ∧ c.nr = 0
  · exact wire_read inv src kpc hist step quiet call pid rd.1 rd.2
  by_cases wr : (siteAt h s).writes ∧ c.nr = 1
  · exact (write_effect inv src hist step quiet call pid wr.1 wr.2).endpoint.refined.wire (by simp)
  exact wire_call_no_io inv src kpc hist step quiet call pid rd wr

end ProvableZdr.Gate.Proof.QuietRest
