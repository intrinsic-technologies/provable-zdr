import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.CloseReply

/-! # Boot ledger: the carried heartbeat `close` (0x400220) at its reply

`close_setup` reads the saved row of the pending close: RIP 0x400232, number 3, descriptor `rbx`
at stage `echoed 0xb7`. Given that the heartbeat socket is connected (`HeartbeatLive`) and that
nothing but the descriptor holds its open file (`SoleHolder`), shared facts the boot rows do not
carry yet, `close_outcome` and `close_edge` give the boot row at the target and the edge facts. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup

/-- PID 1's close emitting the heartbeat socket's close moves `echoed 0xb7` to `closed`. -/
theorem closed_stage {h : List Edge} {e : Edge} {c : Call} {id : Nat}
    (call : e.call = some c) (nr : c.nr = 3) (actor : e.actor = some pid1)
    (packet : e.events.filterMap installed.vsock.output = [.close id])
    (old : (Stage.echoed id 0xb7).Holds h) : Stage.closed.Holds (h ++ [e]) := by
  obtain ⟨hist, chan, count⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
    rw [packet, hist]
    simp [k2d_acquire_eq, call, nr, Stage.sockets, Id.run, pure]
    rw [k2d_emit_eq]
    simp [actor]
  · have ops : vsockOut installed.vsock (history (h ++ [e])) =
        vsockOut installed.vsock (history h) ++ [(some pid1, .close id)] := by
      simp [vsockOut, packet, actor]
    rw [ops]
    unfold channels
    rw [List.foldl_append]
    change channels (vsockOut installed.vsock (history h)) = _ at chan
    unfold channels at chan
    rw [chan]
    simp [Stage.channels]
  · rw [List.filter_append, List.length_append, count]
    simp [call, nr, Stage.acquired]

/-- PID 1's close of the heartbeat socket keeps the observer's phase in `.attest`. -/
theorem close_phase {a : Monitor} {e : Edge} {c : Call} {id : Nat} (call : e.call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 3) (phase : a.session.phase = .attest) (idle : a.active = none)
    (packet : e.events.filterMap installed.vsock.output = [.close id])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (observe installed a e).session.phase = a.session.phase := by
  have ns := nsm_silent log
  cases hf : e.callFile c with
  | none =>
    cases res : c.result <;>
      simp [observe, call, pid, nr, packet, ns, hf, phase, idle, res, boot_file_step_eq, Id.run,
        bind, pure, forIn] <;> (repeat' split) <;> first | exact phase | rfl
  | some f =>
    cases res : c.result <;>
      simp [observe, call, pid, nr, packet, ns, hf, phase, idle, res, boot_file_step_eq, Id.run,
        bind, pure, forIn] <;> (repeat' split) <;> first | exact phase | rfl

/-- The saved row of the pending close, with the `echoed 0xb7` stage. -/
theorem close_setup {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (ph : task.phase = .syscall entry) :
    (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400232 ∧ Engine.syscallNumber entry.context = 3 ∧
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat =
        reg (Pid1Prov.savedIssueContext entry) .rbx ∧
      HeartbeatAt (fun id => .echoed id 0xb7) h s (reg (Pid1Prov.savedIssueContext entry) .rbx) := by
  have mi := k.parts.machine
  have c : callers h ∈ socketChains := by simp [chain, socketChains]
  have row := (saved_rows k.st c k.found).1 ph
  obtain ⟨site, args, -, -⟩ := saved_site mi k.found k.carries
  rw [chain] at row
  simp only [wrapperRow] at row
  obtain ⟨lo, hi, pre, -⟩ := row
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400232 ∧
      (Engine.syscallNumber entry.context).toNat = 3 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
    omega
  obtain ⟨rdi, -, stage⟩ := pre (by omega)
  have small : reg (Pid1Prov.savedIssueContext entry) .rbx < 8 := by
    obtain ⟨id, -, sock, -⟩ := stage
    obtain ⟨f, hf, -⟩ := sockFd_target sock
    refine Nat.lt_of_not_le fun big => ?_
    have none := mi.fds.1.2.2.2.2.2.2.2.2 _ big
    rw [none] at hf; cases hf
  refine ⟨pcnr.1, BitVec.eq_of_toNat_eq pcnr.2, ?_, stage⟩
  rw [args]
  show (BitVec.setWidth 32 ((Pid1Prov.savedIssueContext entry).get .rdi)).toNat = _
  rw [BitVec.toNat_setWidth]
  show reg (Pid1Prov.savedIssueContext entry) .rdi % 2^32 = _
  rw [rdi]; omega

/-- The reply to the carried close, with its descriptor facts. -/
theorem close_replied {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry)
    (live : HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx))
    (sole : SoleHolder s (reg (Pid1Prov.savedIssueContext entry) .rbx)) :
    ∃ id, (Stage.echoed id 0xb7).Holds h ∧ CloseReplied s u es entry task id := by
  obtain ⟨-, nr, fdArg, id, stage, sock, -⟩ := close_setup k chain ph
  subst saved; subst same
  obtain ⟨f, hf, tgt⟩ := sockFd_target sock
  exact ⟨id, stage, close_reply k.parts.machine call cur pend nr fdArg hf tgt live sole k.step⟩

/-- The boot rows at the target of the reply to the carried close. -/
theorem close_outcome {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry)
    (live : HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx))
    (sole : SoleHolder s (reg (Pid1Prov.savedIssueContext entry) .rbx)) :
    CarriedOutcome (callers h) h s (.reply answers) u es entry := by
  obtain ⟨pc, nr, -, -⟩ := close_setup k chain ph
  obtain ⟨site, args, -, ret⟩ := saved_site k.parts.machine k.found k.carries
  obtain ⟨id, stage, rep⟩ := close_replied k chain call cur pend same saved ph live sole
  subst saved; subst same
  have nr3 : (Engine.syscallNumber call.entry.context).toNat = 3 := by rw [nr]; rfl
  have pcRet (v : BitVec 64) : (call.entry.complete v).RIP.toNat = 0x400234 := by rw [ret v, pc]
  have actor : (Edge.mk s (.reply answers) u es).actor = some pid1 := by simp [Edge.actor, cur]
  have callEq : (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, 3, Engine.syscallArguments call.entry.context, some (0 : BitVec 64).toInt⟩ := by
    simp [Edge.call, cur, pend, rep.found, rep.context, write_rax, nr3]
  have packet : es.filterMap installed.vsock.output = [.close id] := by rw [rep.events]; rfl
  have st' := closed_stage callEq rfl actor packet stage
  have scrub : Control.scrubContext u = some (call.entry.complete 0) := by
    simp [Control.scrubContext, rep.found, rep.current, rep.context, bind, Option.bind, guard, pure]
  have raw : rawAt installed (h ++ [⟨s, .reply answers, u, es⟩]) = rawAt installed h := by
    show (channels _).session = (channels _).session
    rw [st'.2.1, stage.2.1]; rfl
  refine ⟨?_, K2a.phase_step (close_phase callEq rfl rfl k.st.phase (attest_phase k.st.phase).1 packet
    rep.nsm) k.st.phase, raw, fun v shown => ?_, fun task' f ph' => ?_, fun task' wait f ph' => ?_⟩
  · intro t task' f
    by_cases ne : t = pid1
    · exact ne
    · exact k.st.only t task' ((rep.others t ne).symm.trans f)
  · rw [scrub] at shown
    rw [← Option.some.inj shown, chain]
    simp only [wrapperRow]
    exact ⟨by rw [pcRet]; decide, by rw [pcRet]; decide, fun p => absurd p (by rw [pcRet]; decide),
      fun _ _ => st'⟩
  · obtain rfl := Option.some.inj (rep.found.symm.trans f); cases ph'
  · obtain rfl := Option.some.inj (rep.found.symm.trans f); cases ph'

/-- The edge facts of the reply to a carried close: PID 1's call 3, the NSM log kept, and the
heartbeat close (`SocketAction.close`). -/
theorem close_edge {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry)
    (live : HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx))
    (sole : SoleHolder s (reg (Pid1Prov.savedIssueContext entry) .rbx)) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 3 ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (SocketAction h ⟨s, .reply answers, u, es⟩ c ∨
        (es.filterMap installed.vsock.output = [] ∧
          socketHistory installed (history (h ++ [⟨s, .reply answers, u, es⟩])) =
            socketHistory installed (history h))) := by
  obtain ⟨-, nr, -, -⟩ := close_setup k chain ph
  obtain ⟨id, stage, rep⟩ := close_replied k chain call cur pend same saved ph live sole
  subst saved; subst same
  have nr3 : (Engine.syscallNumber call.entry.context).toNat = 3 := by rw [nr]; rfl
  have callEq : (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, 3, Engine.syscallArguments call.entry.context, some (0 : BitVec 64).toInt⟩ := by
    simp [Edge.call, cur, pend, rep.found, rep.context, write_rax, nr3]
  have packet : es.filterMap installed.vsock.output = [.close id] := by rw [rep.events]; rfl
  obtain ⟨hist, chan, -⟩ := stage
  refine ⟨_, callEq, rfl, rfl, rep.nsm, .inl (.close id rfl packet ?_ ?_ ?_ ?_ ?_)⟩
  · show (channels (vsockOut installed.vsock (history h))).active.lookup id = some 9000
    rw [chan]; simp [Stage.channels]
  all_goals first
    | (show (socketHistory installed (history h)).creations = 1; rw [hist]; rfl)
    | (show (socketHistory installed (history h)).live = some id; rw [hist]; rfl)
    | (show (socketHistory installed (history h)).heartbeatWritten = octets [0xb7]; rw [hist]; rfl)
    | (show (socketHistory installed (history h)).echo = octets [0xb7]; rw [hist]; rfl)

end ProvableZdr.Gate.Proof.Boot.K2d
