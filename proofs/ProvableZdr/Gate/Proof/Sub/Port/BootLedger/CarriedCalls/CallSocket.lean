import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.Common
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketReply
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.Stages
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Edges
import ProvableZdr.Gate.Contracts.Boot.AttestPhase
import ProvableZdr.Gate.Contracts.Boot.EmissionMonitor
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Fresh

/-! # Boot ledger: edges while PID 1 carries `socket` (0x4001c0) from either `boot::connect` -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- The reply to the pending call (`Syscalls.execute`, then `completeSyscall`). -/
theorem reply_socket {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x400518, 0x400aa7, 0x40000a] ∨ callers h = [0x400518, 0x400ac9, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    CarriedOutcome (callers h) h s (.reply answers) u es entry := by
  have mi := k.parts.machine
  have c : callers h ∈ socketChains := by rcases chain with cc | cc <;> simp [cc, socketChains]
  have row := (saved_rows k.st c k.found).1 ph
  obtain ⟨site, -, -, ret⟩ := K2d.saved_site mi k.found k.carries
  obtain ⟨_, _, regs, _, _⟩ := mi.pid1Ctx.pending k.found ph
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4001da ∧
      (Engine.syscallNumber entry.context).toNat = 41 := by
    rcases chain with cc | cc <;> rw [cc] at row <;> obtain ⟨-, lo, hi, -⟩ := row <;>
      simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at site <;> omega
  obtain ⟨family, kind, protocol⟩ := regs.socket pcnr.2
  subst saved
  subst same
  have nr : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq pcnr.2
  obtain ⟨v, rep⟩ := K2c.socket_reply k.inv mi call cur pend nr k.step
  have rax : (call.entry.complete v).get .rax = v := by
    simp [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]
  have callEq : (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, 41, Engine.syscallArguments call.entry.context, some v.toInt⟩ := by
    simp [Edge.call, cur, pend, rep.found, rep.context, rax, pcnr.2]
  have out : es.filterMap installed.vsock.output = [] := by rw [rep.events]; rfl
  have obs := socket_control_monitor callEq rfl (.inl rfl) k.st.phase
    (attest_phase k.st.phase).1 (nsm_silent rep.nsm) (.inl out)
  have scrub : Control.scrubContext u = some (call.entry.complete v) := by
    simp [Control.scrubContext, rep.found, rep.current, rep.context, bind, Option.bind, guard, pure]
  refine ⟨?_, K2a.phase_step (by rw [obs]) k.st.phase, K2a.raw_step out, ?_, ?_, ?_⟩
  · intro t task' f
    by_cases ne : t = pid1
    · exact ne
    · exact k.st.only t task' ((rep.others t ne).symm.trans f)
  · intro v' shown
    rw [scrub] at shown
    rw [← Option.some.inj shown]
    have rip := ret v
    rw [pcnr.1] at rip
    have rbp := Sub.Kept.complete_regs call.entry v .rbp (by decide)
    have fdOf : ((call.entry.complete v).get .rax).msb = false →
        ∃ id, SockFd u ((call.entry.complete v).get .rax).toNat id ∧
          (Edge.mk s (.reply answers) u es).call = some ⟨pid1, 41, Engine.syscallArguments call.entry.context,
            some (Int.ofNat v.toNat)⟩ ∧ FreshSocket u.external id := by
      intro m
      rw [rax] at m ⊢
      have small : v.toNat < 2^63 := by
        have := BitVec.msb_eq_decide v
        simp [m] at this
        omega
      obtain ⟨id, status, got, fresh⟩ := rep.fd small
      refine ⟨id, by simp [SockFd, got]; rfl, ?_, fresh⟩
      rw [callEq, BitVec.toInt_eq_toNat_of_msb m]
      rfl
    rcases chain with cc | cc <;> rw [cc] at row ⊢ <;> simp only [wrapperRow] at row ⊢
    all_goals
      obtain ⟨cOk, -, -, rbpRow, pre, -⟩ := row
      have old := (pre (by omega)).1
      refine ⟨cOk, by omega, by omega, ?_, fun p => absurd p (by omega), ?_⟩
      · simp only [reg32] at rbpRow ⊢
        rw [rbp]; exact rbpRow
      · try refine ⟨?_, rfl⟩
        intro _ m
        obtain ⟨id, fd, ce, fresh⟩ := fdOf m
        refine ⟨id, ?_, fd, fresh⟩
        rw [rax] at fd
        first
          | exact K2c.socket_stage false ce rfl rfl family kind protocol rfl fd out old
          | exact K2c.socket_stage true ce rfl rfl family kind protocol rfl fd out old
  · intro task' f ph'
    obtain rfl := Option.some.inj (rep.found.symm.trans f)
    cases ph'
  · intro task' wait f ph'
    obtain rfl := Option.some.inj (rep.found.symm.trans f)
    cases ph'

/-- The edge facts of the reply to a carried `socket`: the edge records PID 1's call 41, keeps
the NSM log, and is either a measured acquisition (`SocketAction.acquire`) or leaves the socket
history and emits nothing. -/
theorem socket_edge_facts {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x400518, 0x400aa7, 0x40000a] ∨ callers h = [0x400518, 0x400ac9, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 41 ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (SocketAction h ⟨s, .reply answers, u, es⟩ c ∨
        (es.filterMap installed.vsock.output = [] ∧
          socketHistory installed (history (h ++ [⟨s, .reply answers, u, es⟩])) =
            socketHistory installed (history h))) := by
  have mi := k.parts.machine
  have c : callers h ∈ socketChains := by rcases chain with cc | cc <;> simp [cc, socketChains]
  have row := (saved_rows k.st c k.found).1 ph
  obtain ⟨site, -, -, -⟩ := K2d.saved_site mi k.found k.carries
  obtain ⟨_, _, regs, _, _⟩ := mi.pid1Ctx.pending k.found ph
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4001da ∧
      (Engine.syscallNumber entry.context).toNat = 41 := by
    rcases chain with cc | cc <;> rw [cc] at row <;> obtain ⟨-, lo, hi, -⟩ := row <;>
      simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at site <;> omega
  have before : ∃ second : Bool, (if second then Stage.closed else Stage.fresh).Holds h := by
    rcases chain with cc | cc <;> rw [cc] at row <;> simp only [wrapperRow] at row <;>
      obtain ⟨-, -, -, -, pre, -⟩ := row
    · exact ⟨false, (pre (by omega)).1⟩
    · exact ⟨true, (pre (by omega)).1⟩
  obtain ⟨second, old⟩ := before
  obtain ⟨family, kind, protocol⟩ := regs.socket pcnr.2
  subst saved
  subst same
  have nr : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq pcnr.2
  obtain ⟨v, rep⟩ := K2c.socket_reply k.inv mi call cur pend nr k.step
  have rax : (call.entry.complete v).get .rax = v := by
    simp [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]
  have callEq : (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, 41, Engine.syscallArguments call.entry.context, some v.toInt⟩ := by
    simp [Edge.call, cur, pend, rep.found, rep.context, rax, pcnr.2]
  have out : es.filterMap installed.vsock.output = [] := by rw [rep.events]; rfl
  refine ⟨_, callEq, rfl, rfl, rep.nsm, ?_⟩
  obtain ⟨hist, chan, count⟩ := old
  cases m : v.msb with
  | false =>
    left
    have small : v.toNat < 2^63 := by
      have := BitVec.msb_eq_decide v
      simp [m] at this
      omega
    obtain ⟨id, status, got, fresh⟩ := rep.fd small
    refine .acquire v.toNat id rfl family kind protocol ?_ (by simp [got]; rfl) out ?_ ?_ ?_
    · rw [BitVec.toInt_eq_toNat_of_msb m]; rfl
    · show (socketHistory installed (history h)).live = none
      rw [hist]; cases second <;> rfl
    · show (socketHistory installed (history h)).creations = 0 ∨
        (socketHistory installed (history h)).creations = 1 ∧
          (socketHistory installed (history h)).heartbeatClosed = true
      rw [hist]; cases second <;> simp [Stage.sockets]
    · rw [count]; cases second <;> simp [Stage.acquired]
  | true =>
    right
    refine ⟨out, (K2c.socket_stage_failed second callEq rfl rfl family kind protocol ?_ out ⟨hist, chan, count⟩).2⟩
    intro r got
    cases got
    have := BitVec.msb_eq_decide v
    rw [m] at this
    rw [BitVec.toInt_eq_toNat_cond]
    simp at this
    split <;> omega

/-- The socket acquisition wrapper never blocks. -/
theorem socket_not_blocked {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry) (chain : callers h = [0x400518, 0x400aa7, 0x40000a] ∨ callers h = [0x400518, 0x400ac9, 0x40000a])
    (ph : task.phase = .blocked entry wait) : False := by
  have c : callers h ∈ socketChains := by rcases chain with cc | cc <;> simp [cc, socketChains]
  have row := (saved_rows k.st c k.found).2 wait ph
  obtain ⟨site, -, -, -⟩ := K2d.saved_site k.parts.machine k.found k.carries
  have nr : (Engine.syscallNumber entry.context).toNat = 41 := by
    rcases chain with cc | cc <;> rw [cc] at row <;> obtain ⟨-, lo, hi, -⟩ := row <;>
      simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at site <;> omega
  have args := k.parts.stop.pid1WaitArgs k.found ph
  have nr' : Engine.syscallNumber entry.context = 41 := BitVec.eq_of_toNat_eq nr
  cases wait with
  | socket sw =>
    cases sw with
    | vsock vw =>
      cases vw with
      | send it =>
        have one := k.parts.machine.pid1Ctx.blocked_send_number k.found ph
        omega
      | _ => simp_all [Extra.KernelStop.ParentWaitArgs]
  | _ => simp_all [Extra.KernelStop.ParentWaitArgs]

/-- The resume of the blocked call (`Syscalls.resume`). -/
theorem resume_socket {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry) (chain : callers h = [0x400518, 0x400aa7, 0x40000a] ∨ callers h = [0x400518, 0x400ac9, 0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry :=
  (socket_not_blocked k chain ph).elim

/-- Carried-call step lemma for `bootLedger_step`. -/
theorem outcome_socket {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (chain : callers h = [0x400518, 0x400aa7, 0x40000a] ∨ callers h = [0x400518, 0x400ac9, 0x40000a]) :
    CarriedOutcome (callers h) h s d u es entry := by
  have c : callers h ∈ socketChains := by
    simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false]
    first | (rcases chain with c | c <;> simp [c]) | simp [chain]
  refine outcome_by_turn k c ?_ ?_
  · rintro answers call rfl cur pend same saved ph
    exact reply_socket k chain call cur pend same saved ph
  · rintro answers wait rfl ph off
    exact resume_socket k chain ph off

end ProvableZdr.Gate.Proof.Boot
