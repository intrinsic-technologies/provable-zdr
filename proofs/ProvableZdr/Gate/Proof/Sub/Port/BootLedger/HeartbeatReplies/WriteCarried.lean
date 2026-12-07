import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.Common
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteReply
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteStage
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Edges
import ProvableZdr.Gate.Contracts.Boot.SocketAction

/-! # Boot ledger: the carried heartbeat `write` (0x400160) at its reply

`write_setup` reads the saved row of the pending write: RIP 0x40016e, number 1, arguments
`(rbx, 0x40714e, 1)` and the `connected` stage at descriptor `rbx`. `write_outcome` and
`write_edge` give the boot row at the target and the edge facts from `write_reply`. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup

theorem sockFd_target {s : KernelState} {fd id : Nat} (sock : SockFd s fd id) :
    ∃ f, descriptorFile? s pid1 fd = some f ∧ f.target = .socket id := by
  unfold SockFd at sock
  cases hd : descriptorFile? s pid1 fd with
  | none => simp [hd] at sock
  | some f =>
    refine ⟨f, rfl, ?_⟩
    rw [hd, Option.bind_some] at sock
    change (match f.target with | .socket sock => some sock | _ => none) = some id at sock
    split at sock
    · rename_i i hi
      cases sock
      exact hi
    · cases sock

theorem sockFd_kept {s u : KernelState} {fd id : Nat} (kept : Kept s u) (sock : SockFd s fd id) :
    SockFd u fd id := by
  unfold SockFd; rw [kept.fds]; exact sock

theorem peer_of_same {s u : KernelState} {f : OpenFile} (same : SamePeers s.external.sockets u.external.sockets)
    {p : Nat × Nat} (hp : installed.vsock.peer u f = some p) : installed.vsock.peer s f = some p := by
  rw [vsock_peer_eq] at hp ⊢
  cases ht : f.target with
  | socket i =>
    simp only [ht, KernelData.socketForTarget?, KernelData.socket?] at hp ⊢
    have si := same i
    cases hu : u.external.sockets.socket? i with
    | none => simp [hu] at hp
    | some su =>
      rw [hu] at hp si
      cases hs : s.external.sockets.socket? i with
      | none => rw [hs] at si; cases si
      | some s0 =>
        rw [hs] at si
        have pe : peerOf su = peerOf s0 := Option.some.inj si
        unfold peerOf at pe
        cases h1 : su.vsockState? with
        | none => simp [h1] at hp
        | some v1 =>
          cases h2 : s0.vsockState? with
          | none => cases v1 <;> simp_all
          | some v2 => cases v1 <;> cases v2 <;> simp_all
  | _ => simp [ht, KernelData.socketForTarget?] at hp

theorem livePeer_kept {s u : KernelState} {fd port} (kept : Kept s u) (old : LivePeerFd s fd port) :
    LivePeerFd u fd port := by
  obtain ⟨f,id,opened,target,peer⟩ := old
  exact ⟨f,id,(kept.fds fd).trans opened,target,peer_of_same (fun i => (kept.peers i).symm) peer⟩

theorem peerFd_kept {s u : KernelState} {fd : Nat} (kept : Kept s u) (old : PeerFd s fd) : PeerFd u fd := by
  refine ⟨fun f found p hp => old.1 f (kept.fds fd ▸ found) p (peer_of_same kept.peers hp),
    fun f found sock peer hs hv => ?_⟩
  have found' := kept.fds fd ▸ found
  cases ht : f.target with
  | socket i =>
    rw [ht] at hs
    have si := kept.peers i
    change u.external.sockets.socket? i = some sock at hs
    rw [hs] at si
    cases h0 : s.external.sockets.socket? i with
    | none => rw [h0] at si; cases si
    | some s0 =>
      rw [h0] at si
      have pe : peerOf sock = peerOf s0 := Option.some.inj si
      have v0 : s0.vsockState? = some (.connecting peer) := by
        unfold peerOf at pe
        rw [hv] at pe
        revert pe
        cases s0.vsockState? with
        | none => simp
        | some st => cases st <;> simp_all
      exact old.2 f found' s0 peer (by rw [ht]; exact h0) v0
  | _ => rw [ht] at hs; cases hs

/-- The saved row of the pending write, with the `connected` stage. -/
theorem write_setup {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x40057f, 0x400ab7, 0x40000a])
    (ph : task.phase = .syscall entry) :
    (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x40016e ∧ Engine.syscallNumber entry.context = 1 ∧
      reg (Pid1Prov.savedIssueContext entry) .rax = 1 ∧
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat =
        reg (Pid1Prov.savedIssueContext entry) .rbx ∧
      reg (Pid1Prov.savedIssueContext entry) .rdi = reg (Pid1Prov.savedIssueContext entry) .rbx ∧
      (Engine.syscallArguments entry.context).arg2 = 0x40714e ∧
      (Engine.syscallArguments entry.context).arg3 = 1 ∧
      HeartbeatAt .connected h s (reg (Pid1Prov.savedIssueContext entry) .rbx) := by
  have mi := k.parts.machine
  have c : callers h ∈ socketChains := by simp [chain, socketChains]
  have row := (saved_rows k.st c k.found).1 ph
  obtain ⟨site, args, -, -⟩ := saved_site mi k.found k.carries
  rw [chain] at row
  simp only [wrapperRow] at row
  obtain ⟨lo, hi, pre, -⟩ := row
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x40016e ∧
      (Engine.syscallNumber entry.context).toNat = 1 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
    omega
  obtain ⟨rdi, rsi, rdx, nrRow, stage⟩ := pre (by omega)
  have conn : HeartbeatAt .connected h s (reg (Pid1Prov.savedIssueContext entry) .rbx) := stage
  have small : reg (Pid1Prov.savedIssueContext entry) .rbx < 8 := by
    obtain ⟨id, -, sock, -⟩ := conn
    obtain ⟨f, hf, -⟩ := sockFd_target sock
    refine Nat.lt_of_not_le fun big => ?_
    have none := mi.fds.1.2.2.2.2.2.2.2.2 _ big
    rw [none] at hf; cases hf
  refine ⟨pcnr.1, BitVec.eq_of_toNat_eq pcnr.2, nrRow pcnr.1, ?_, rdi, ?_, ?_, conn⟩
  · rw [args]
    show (BitVec.setWidth 32 ((Pid1Prov.savedIssueContext entry).get .rdi)).toNat = _
    rw [BitVec.toNat_setWidth]
    show reg (Pid1Prov.savedIssueContext entry) .rdi % 2^32 = _
    rw [rdi]; omega
  · rw [args]; exact BitVec.eq_of_toNat_eq rsi
  · rw [args]; exact BitVec.eq_of_toNat_eq rdx

/-- What the reply to the carried write does, at the edge. -/
theorem write_replied {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x40057f, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ id, (Stage.connected id).Holds h ∧ SockFd s (reg (Pid1Prov.savedIssueContext entry) .rbx) id ∧
      PeerFd s (reg (Pid1Prov.savedIssueContext entry) .rbx) ∧
      WriteReplied s u es entry task (reg (Pid1Prov.savedIssueContext entry) .rbx) id := by
  obtain ⟨-, nr, -, fdArg, -, bufArg, lenArg, id, stage, sock, peer, _⟩ := write_setup k chain ph
  subst saved; subst same
  exact ⟨id, stage, sock, peer, write_reply k.parts.machine k.inv.endpoint.refined.machine.images call cur pend nr
    fdArg bufArg lenArg sock peer k.step⟩

theorem write_rax (entry : SyscallEntry) (v : BitVec 64) : (entry.complete v).get .rax = v := by
  simp [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]

/-- The boot rows at the target of the reply to the carried write. -/
theorem write_outcome {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x40057f, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    CarriedOutcome (callers h) h s (.reply answers) u es entry := by
  obtain ⟨pc, nr, nrRow, -, rdi, bufArg, lenArg, _, _, _, _, liveSource⟩ := write_setup k chain ph
  obtain ⟨site, args, -, ret⟩ := saved_site k.parts.machine k.found k.carries
  obtain ⟨id, stage, sock, peer, rep⟩ := write_replied k chain call cur pend same saved ph
  subst saved; subst same
  have rsi : reg (Pid1Prov.savedIssueContext call.entry) .rsi = 0x40714e := by
    rw [args] at bufArg; exact congrArg BitVec.toNat bufArg
  have rdx : reg (Pid1Prov.savedIssueContext call.entry) .rdx = 1 := by
    rw [args] at lenArg; exact congrArg BitVec.toNat lenArg
  have nr1 : (Engine.syscallNumber call.entry.context).toNat = 1 := by rw [nr]; rfl
  have rbx (v : BitVec 64) : reg (call.entry.complete v) .rbx = reg (Pid1Prov.savedIssueContext call.entry) .rbx := by
    simp only [reg]; rw [Sub.Kept.complete_regs call.entry v .rbx (by decide)]
  have pcRet (v : BitVec 64) : (call.entry.complete v).RIP.toNat = 0x400170 := by rw [ret v, pc]
  have actor : (Edge.mk s (.reply answers) u es).actor = some pid1 := by simp [Edge.actor, cur]
  rw [chain]
  -- the returned cases share the rows at the RET
  have returnedRows (v : BitVec 64) (st : Stage) (hst : st.Holds (h ++ [⟨s, .reply answers, u, es⟩]))
      (kept : Kept s u) (found : u.external.task? pid1 = some {call.task with phase := .user})
      (current : u.external.current = some pid1)
      (context : Machine.ThreadContext.capture u = call.entry.complete v)
      (rows : st = .connected id ∧ v ≠ 1 ∨ st = .sent id ∧ v = 1 ∧
        LivePeerFd u (reg (Pid1Prov.savedIssueContext call.entry) .rbx) 9000) :
      (∀ v', Control.scrubContext u = some (call.entry.complete v') →
        wrapperRow [0x40057f, 0x400ab7, 0x40000a] .running (h ++ [⟨s, .reply answers, u, es⟩]) u
          (call.entry.complete v')) ∧
      (∀ task', u.external.task? pid1 = some task' → task'.phase = .syscall call.entry →
        wrapperRow [0x40057f, 0x400ab7, 0x40000a] (.inCall false) (h ++ [⟨s, .reply answers, u, es⟩]) u
          (Pid1Prov.savedIssueContext call.entry)) ∧
      (∀ task' wait, u.external.task? pid1 = some task' → task'.phase = .blocked call.entry wait →
        wrapperRow [0x40057f, 0x400ab7, 0x40000a] (.inCall true) (h ++ [⟨s, .reply answers, u, es⟩]) u
          (Pid1Prov.savedIssueContext call.entry)) := by
    have scrub : Control.scrubContext u = some (call.entry.complete v) := by
      simp [Control.scrubContext, found, current, context, bind, Option.bind, guard, pure]
    have sk := sockFd_kept kept sock
    have pk := peerFd_kept kept peer
    refine ⟨fun v' shown => ?_, fun task' f ph' => ?_, fun task' wait f ph' => ?_⟩
    · rw [scrub] at shown
      rw [← Option.some.inj shown]
      simp only [wrapperRow]
      refine ⟨by rw [pcRet]; decide, by rw [pcRet]; decide, fun p => absurd p (by rw [pcRet]; decide), fun _ => ?_⟩
      rw [write_rax, rbx]
      rcases rows with ⟨rfl, ne⟩ | ⟨rfl, rfl, live⟩
      · exact ⟨fun _ => ⟨id, hst, sk, pk, livePeer_kept kept liveSource⟩, fun one => absurd one ne⟩
      · exact ⟨fun bad => absurd bad (by decide), fun _ => ⟨id, hst, sk, pk, live⟩⟩
    · obtain rfl := Option.some.inj (found.symm.trans f); cases ph'
    · obtain rfl := Option.some.inj (found.symm.trans f); cases ph'
  have onlyOf (kept : Kept s u) : LinuxUserProofs.VM.OnlyTask u pid1 := by
    intro t task' f
    by_cases ne : t = pid1
    · exact ne
    · exact k.st.only t task' ((kept.others t ne).symm.trans f)
  cases rep with
  | returned v ne events found current context kept =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 1, Engine.syscallArguments call.entry.context, some v.toInt⟩ := by
      simp [Edge.call, cur, pend, found, context, write_rax, nr1]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    have st' := (quiet_stage (h := h) callEq (by simp) (.inl (by simp)) out stage).1
    obtain ⟨d, p, b⟩ := returnedRows v _ st' kept found current context (.inl ⟨rfl, ne⟩)
    exact ⟨onlyOf kept, K2a.phase_step (write_phase callEq rfl rfl k.st.phase (attest_phase k.st.phase).1
      out kept.nsm) k.st.phase, K2a.raw_step out, d, p, b⟩
  | sent events found current context kept f file peerOk =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 1, Engine.syscallArguments call.entry.context, some (1 : BitVec 64).toInt⟩ := by
      simp [Edge.call, cur, pend, found, context, write_rax, nr1]
    have packet : es.filterMap installed.vsock.output = [.stream id (octets [0xb7])] := by rw [events]; rfl
    have st' := sent_stage callEq rfl actor packet stage
    obtain ⟨f', hf', tgt⟩ := sockFd_target sock
    obtain rfl := Option.some.inj (hf'.symm.trans file)
    have peerU := livePeer_kept kept (show LivePeerFd s _ 9000 from ⟨f',id,hf',tgt,peerOk⟩)
    obtain ⟨d, p, b⟩ := returnedRows 1 _ st' kept found current context (.inr ⟨rfl,rfl,peerU⟩)
    have fdEq : (BitVec.setWidth 32 (Engine.syscallArguments call.entry.context).arg1).toNat =
        reg (Pid1Prov.savedIssueContext call.entry) .rbx := (write_setup k chain ph).2.2.2.1
    have callFile : (Edge.mk s (.reply answers) u es).callFile
        ⟨pid1, 1, Engine.syscallArguments call.entry.context, some (1 : BitVec 64).toInt⟩ = some f' := by
      simp only [Edge.callFile]; rw [fdEq]; exact hf'
    have sid : installed.vsock.socketId f' = some id := by
      change (match f'.target with | .socket sock => some sock | _ => none) = some id
      rw [tgt]
    have obs := heartbeat_monitor (m := installed) (monAt installed h) callEq rfl (.inr rfl) callFile tgt
      peerOk sid k.st.phase (attest_phase k.st.phase).1 (attest_phase k.st.phase).2 (nsm_silent kept.nsm)
      (.inr ⟨_, packet⟩)
    have raw : rawAt installed (h ++ [⟨s, .reply answers, u, es⟩]) = rawAt installed h := by
      show (channels _).session = (channels _).session
      rw [st'.2.1, stage.2.1]; rfl
    exact ⟨onlyOf kept, K2a.phase_step (by rw [obs]) k.st.phase, raw, d, p, b⟩
  | blocked t' wt events found phB kept =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 1, Engine.syscallArguments call.entry.context, none⟩ := by
      simp [Edge.call, cur, pend, found, phB, nr1]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    have st' := (quiet_stage (h := h) callEq (by simp) (.inl (by simp)) out stage).1
    refine ⟨onlyOf kept, K2a.phase_step (write_phase callEq rfl rfl k.st.phase (attest_phase k.st.phase).1
      out kept.nsm) k.st.phase, K2a.raw_step out, ?_, ?_, ?_⟩
    · intro v shown
      rw [scrub_none_of_carries found (.inr (.inl ⟨wt, phB⟩))] at shown
      cases shown
    · intro task' f ph'
      obtain rfl := Option.some.inj (found.symm.trans f)
      rw [phB] at ph'; cases ph'
    · intro task' wait f ph'
      simp only [wrapperRow]
      refine ⟨by omega, by omega, fun _ => ⟨rdi, rsi, rdx, fun _ => nrRow, ?_⟩, fun p => absurd p (by omega)⟩
      exact ⟨id, st', sockFd_kept kept sock, peerFd_kept kept peer, livePeer_kept kept liveSource⟩

/-- The edge facts of the reply to a carried write: PID 1's call 1, the NSM log kept, and either
the measured heartbeat send (`SocketAction.send`) or no socket output and the socket history kept. -/
theorem write_edge {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x40057f, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (SocketAction h ⟨s, .reply answers, u, es⟩ c ∨
        (es.filterMap installed.vsock.output = [] ∧
          socketHistory installed (history (h ++ [⟨s, .reply answers, u, es⟩])) =
            socketHistory installed (history h))) := by
  obtain ⟨-, nr, -, fdEq, -, -, -, -⟩ := write_setup k chain ph
  obtain ⟨id, stage, sock, -, rep⟩ := write_replied k chain call cur pend same saved ph
  subst saved; subst same
  have nr1 : (Engine.syscallNumber call.entry.context).toNat = 1 := by rw [nr]; rfl
  cases rep with
  | returned v ne events found current context kept =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 1, Engine.syscallArguments call.entry.context, some v.toInt⟩ := by
      simp [Edge.call, cur, pend, found, context, write_rax, nr1]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    exact ⟨_, callEq, rfl, rfl, kept.nsm, .inr ⟨out, (quiet_stage (h := h) callEq (by simp) (.inl (by simp)) out stage).2⟩⟩
  | blocked t' wt events found phB kept =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 1, Engine.syscallArguments call.entry.context, none⟩ := by
      simp [Edge.call, cur, pend, found, phB, nr1]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    exact ⟨_, callEq, rfl, rfl, kept.nsm, .inr ⟨out, (quiet_stage (h := h) callEq (by simp) (.inl (by simp)) out stage).2⟩⟩
  | sent events found current context kept f file peerOk =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 1, Engine.syscallArguments call.entry.context, some (1 : BitVec 64).toInt⟩ := by
      simp [Edge.call, cur, pend, found, context, write_rax, nr1]
    have packet : es.filterMap installed.vsock.output = [.stream id (octets [0xb7])] := by rw [events]; rfl
    obtain ⟨f', hf', tgt⟩ := sockFd_target sock
    obtain rfl := Option.some.inj (hf'.symm.trans file)
    have callFile : (Edge.mk s (.reply answers) u es).callFile
        ⟨pid1, 1, Engine.syscallArguments call.entry.context, some (1 : BitVec 64).toInt⟩ = some f' := by
      simp only [Edge.callFile]; rw [fdEq]; exact hf'
    obtain ⟨hist, chan, -⟩ := stage
    refine ⟨_, callEq, rfl, rfl, kept.nsm, .inl (.send id f' rfl callFile tgt peerOk packet ?_ ?_ ?_ ?_ ?_ ?_)⟩
    · show (channels (vsockOut installed.vsock (history h))).active.lookup id = some 9000
      rw [chan]; simp [Stage.channels]
    · show (channels (vsockOut installed.vsock (history h))).heartbeat = .empty
      rw [chan]; rfl
    all_goals first
      | (show (socketHistory installed (history h)).creations = 1; rw [hist]; rfl)
      | (show (socketHistory installed (history h)).connected = true; rw [hist]; rfl)
      | (show (socketHistory installed (history h)).live = some id; rw [hist]; rfl)
      | (show (socketHistory installed (history h)).heartbeatWritten = .empty; rw [hist]; rfl)

end ProvableZdr.Gate.Proof.Boot.K2d
