import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CarriedStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.Common
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.CloseCarried

/-! # Boot ledger: edges while PID 1 carries the heartbeat `close` (0x400220) -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- The successful heartbeat send supplies the live VSOCK peer in this wrapper's row. -/
theorem close_live {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (ph : task.phase = .syscall entry) :
    K2d.HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx) := by
  obtain ⟨_,_,_,_,_,_,_,live⟩ := K2d.close_setup k chain ph
  exact K2d.heartbeatLive_of_peer live

/-- Closing the unique socket slot releases the last reference in the pre-fork kernel. -/
theorem close_sole {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (ph : task.phase = .syscall entry) :
    K2d.SoleHolder s (reg (Pid1Prov.savedIssueContext entry) .rbx) := by
  obtain ⟨_,_,arg,_,_,sock,_⟩ := K2d.close_setup k chain ph
  obtain ⟨f,opened,target⟩ := K2d.sockFd_target sock
  have fdOne := socketSlotOne k.parts.machine.fds.1 opened target
  cases carried_turn k with
  | reply call cur pend same saved _ =>
    intro t table desc found tableAt slotAt
    obtain rfl := Option.some.inj (k.found.symm.trans found)
    have fd := (congrArg (fun e : SyscallEntry =>
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat) saved).trans arg
    have atSlot : Extra.KernelStop.Pid1SocketFiles.slot s.external
        ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some desc.openFileId := by
      simp only [Extra.KernelStop.Pid1SocketFiles.slot,fd,k.found,tableAt,slotAt,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    have stored : s.external.openFiles.openFiles.get? desc.openFileId = some f := by
      simpa only [descriptorFile?,k.found,tableAt,slotAt,Option.bind_eq_bind,Option.bind_some] using opened
    have sole := soleBeforeFork k.inv k.noFork k.socketStorage.1 call desc.openFileId f _ atSlot stored target
    rw [same,fd] at sole
    apply sole
    intro n atN
    have openedN : descriptorFile? s pid1 n = some f := by
      simp only [Extra.KernelStop.Pid1SocketFiles.slot,k.found,tableAt,Option.bind_some,
        Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atN
      obtain ⟨other,hit,eq⟩ := atN
      simpa only [descriptorFile?,k.found,tableAt,hit,eq,Option.bind_eq_bind,Option.bind_some] using stored
    exact (socketSlotOne k.parts.machine.fds.1 openedN target).trans fdOne.symm

/-- The reply to the pending call (`Syscalls.execute`, then `completeSyscall`). -/
theorem reply_close {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    CarriedOutcome (callers h) h s (.reply answers) u es entry :=
  K2d.close_outcome k chain call cur pend same saved ph (close_live k chain ph) (close_sole k chain ph)

/-- The edge facts of the reply to a carried `close`: the edge records PID 1's call 3, keeps the
NSM log, and is the heartbeat close (`SocketAction.close`). -/
theorem close_edge_facts {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 3 ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (SocketAction h ⟨s, .reply answers, u, es⟩ c ∨
        (es.filterMap installed.vsock.output = [] ∧
          socketHistory installed (history (h ++ [⟨s, .reply answers, u, es⟩])) =
            socketHistory installed (history h))) :=
  K2d.close_edge k chain call cur pend same saved ph (close_live k chain ph) (close_sole k chain ph)

/-- The resume of the blocked call (`Syscalls.resume`). -/
theorem resume_close {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry :=
  (K2d.close_not_blocked k chain ph).elim

/-- Carried-call step lemma for `bootLedger_step`. -/
theorem outcome_close {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a]) :
    CarriedOutcome (callers h) h s d u es entry := by
  have c : callers h ∈ socketChains := by
    simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false]
    first | (rcases chain with c | c <;> simp [c]) | simp [chain]
  refine outcome_by_turn k c ?_ ?_
  · rintro answers call rfl cur pend same saved ph
    exact reply_close k chain call cur pend same saved ph
  · rintro answers wait rfl ph off
    exact resume_close k chain ph off

end ProvableZdr.Gate.Proof.Boot
