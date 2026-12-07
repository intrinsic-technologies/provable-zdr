import ProvableZdr.Gate.Contracts.Cleanup.PauseEdge
import ProvableZdr.Gate.Contracts.Cleanup.CallTrace
import ProvableZdr.Gate.Contracts.Cleanup.Monitor

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- At the actual pause reply the existing wire plan, source draws and NSM log
satisfy the successor obligations. The monitor checks the earlier truncation
if inode 7 exists. -/
theorem pid1_pause_trace {h s w} (inv : Invariant installed h s w)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) :
    ∃ u, Engine.step P s (.reply []) = .next u [] ∧
      let e := Edge.mk s (.reply []) u []
      EdgeFacts installed e ∧ CleanupCallTrace h w e ∧
      ((monAt installed (h ++ [e])).valid = true ↔
        s.external.fileSystem.contents.get? 7 = none ∨
        ((monAt installed h).truncateAttempted = true ∧ (monAt installed h).session.phase = .paused)) := by
  obtain ⟨u,_,step,_,_,call,facts,_,_,_,log,_,_⟩ := pid1_pause_edge inv pending nr
  refine ⟨u,step,facts,cleanup_call_trace inv call (by change 34 ∈ ([2,3,34,61,62,230] : List Nat); decide)
    rfl log,?_⟩
  let e := Edge.mk s (.reply []) u []
  have guardIff := observe_pause_valid_iff (a := monAt installed h) (e := e) rfl (nsm_silent log) call
  simp only [inv.endpoint.monitor,true_and] at guardIff
  simpa only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] using guardIff

end ProvableZdr.Gate.Proof.Cleanup
