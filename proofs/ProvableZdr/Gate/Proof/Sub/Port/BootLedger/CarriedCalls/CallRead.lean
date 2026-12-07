import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Quiet
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadResume

/-! # Boot ledger: edges while PID 1 carries the heartbeat `read` (0x4000c0) -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- The successful heartbeat send supplies the live VSOCK peer in this wrapper's row. -/
theorem read_live {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (ph : task.phase = .syscall entry) :
    K2d.HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,live⟩ := K2d.read_setup k chain ph
  exact K2d.heartbeatLive_of_peer live

/-- The reply to the pending call (`Syscalls.execute`, then `completeSyscall`). -/
theorem reply_read {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    CarriedOutcome (callers h) h s (.reply answers) u es entry :=
  K2d.read_outcome k chain call cur pend same saved ph (read_live k chain ph)

/-- The edge facts of the reply to a carried `read`: the edge records PID 1's call 0, keeps the
NSM log, and is either the heartbeat echo (`SocketAction.receive`) or emits nothing and keeps the
socket history. -/
theorem read_edge_facts {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (SocketAction h ⟨s, .reply answers, u, es⟩ c ∨
        (es.filterMap installed.vsock.output = [] ∧
          socketHistory installed (history (h ++ [⟨s, .reply answers, u, es⟩])) =
            socketHistory installed (history h))) :=
  K2d.read_edge k chain call cur pend same saved ph (read_live k chain ph)

/-- The resume of the blocked call (`Syscalls.resume`). -/
theorem resume_read {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry := by
  exact K2d.read_resume_outcome k chain ph off

/-- Carried-call step lemma for `bootLedger_step`. -/
theorem outcome_read {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a]) :
    CarriedOutcome (callers h) h s d u es entry := by
  have c : callers h ∈ socketChains := by
    simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false]
    first | (rcases chain with c | c <;> simp [c]) | simp [chain]
  refine outcome_by_turn k c ?_ ?_
  · rintro answers call rfl cur pend same saved ph
    exact reply_read k chain call cur pend same saved ph
  · rintro answers wait rfl ph off
    exact resume_read k chain ph off

end ProvableZdr.Gate.Proof.Boot
