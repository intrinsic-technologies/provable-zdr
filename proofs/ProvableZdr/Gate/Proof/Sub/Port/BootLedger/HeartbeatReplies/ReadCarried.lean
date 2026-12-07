import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteCarried
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadReply
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Proof.Crypto.Memory

/-! # Boot ledger: the carried heartbeat `read` (0x4000c0) at its reply

`read_setup` reads the saved row of the pending read: RIP 0x4000ce, number 0, arguments
`(rbx, r14, 1)` with `r14 = rsp + 15`, and the `sent` stage at descriptor `rbx`. Given that the
heartbeat socket is connected (`HeartbeatLive`, a shared fact the boot rows do not carry yet),
`read_outcome` and `read_edge` give the boot row at the target and the edge facts. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-- PID 1's descriptor `fd` names a connected socket. -/
def HeartbeatLive (s : KernelState) (fd : Nat) : Prop :=
  ∀ f, descriptorFile? s pid1 fd = some f → ∃ sock p q, s.external.socketForTarget? f.target = some sock ∧
    sock.protocolState = .vsock (.connected p q)

/-- Resolving the observer's peer also identifies the concrete connected VSOCK state. -/
theorem heartbeatLive_of_peer {s : KernelState} {fd port} (live : LivePeerFd s fd port) : HeartbeatLive s fd := by
  obtain ⟨f,_,opened,_,seen⟩ := live
  intro g found
  obtain rfl := Option.some.inj (opened.symm.trans found)
  rw [vsock_peer_eq] at seen
  cases sock : s.external.socketForTarget? f.target with
  | none => simp [sock] at seen
  | some sock' =>
    cases proto : sock'.protocolState with
    | vsock st =>
      cases st <;> first | exact ⟨_,_,_,rfl,proto⟩ | simp [sock,Socket.vsockState?,proto] at seen

expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire as k2d_acquire_eq

/-- A positive one-byte heartbeat read moves `sent` to `echoed b`. -/
theorem echo_stage {h : List Edge} {e : Edge} {c : Call} {id : Nat} {b : UInt8}
    (call : e.call = some c) (nr : c.nr = 0) (tid : c.tid = pid1)
    (file : (e.callFile c).bind installed.vsock.socketId = some id) (result : c.result = some 1)
    (out : e.events.filterMap installed.vsock.output = [])
    (bytes : returnedBytes e c c.args.arg2 = some (octets [b]))
    (old : (Stage.sent id).Holds h) : (Stage.echoed id b).Holds (h ++ [e]) := by
  obtain ⟨hist, chan, count⟩ := old
  refine ⟨?_, (congrArg channels (K2c.vsockOut_quiet out)).trans chan, ?_⟩
  · rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
    rw [out, hist]
    simp [k2d_acquire_eq, call, nr, tid, file, result, bytes, Stage.sockets, Id.run, pure]
  · rw [List.filter_append, List.length_append, count]
    simp [call, nr, Stage.acquired]

/-- A one-byte observation of PID 1's memory is its gate byte. -/
theorem memory_one {u : KernelState} {a : Nat} {bs : ByteArray} (read : memory u pid1 a 1 = some bs) :
    ∃ b, bs = octets [b] ∧ Control.gateByte u a = some b := by
  unfold memory at read
  simp only [bind, Option.bind] at read
  cases ht : u.external.task? pid1 with
  | none => simp [ht] at read
  | some t =>
    simp only [ht] at read
    cases hs : u.external.space? t.space with
    | none => simp [hs] at read
    | some space =>
      simp only [hs] at read
      generalize hb : (space.readPrefix u.external.backing .read a 1).bytes = bytes at read
      cases bytes with
      | nil => simp [guard] at read
      | cons x rest =>
        cases rest with
        | cons y more => simp [guard] at read
        | nil =>
          simp [guard, pure] at read
          refine ⟨x, read.symm, ?_⟩
          have one := (Crypto.readPrefix_bytes (space := space) (backing := u.external.backing) [x] a).mp hb
            ⟨0, by simp⟩
          simp only [Nat.add_zero] at one
          rw [ProvableZdr.Gate.Proof.gateByte_eq_data]
          simp [ProvableZdr.Gate.Proof.gateByteData, ht, hs, one.1, one.2]

/-- The saved row of the pending read, with the `sent` stage. -/
theorem read_setup {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (ph : task.phase = .syscall entry) :
    (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000ce ∧ Engine.syscallNumber entry.context = 0 ∧
      reg (Pid1Prov.savedIssueContext entry) .rax = 0 ∧
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat =
        reg (Pid1Prov.savedIssueContext entry) .rbx ∧
      reg (Pid1Prov.savedIssueContext entry) .rdi = reg (Pid1Prov.savedIssueContext entry) .rbx ∧
      reg (Pid1Prov.savedIssueContext entry) .rsi = reg (Pid1Prov.savedIssueContext entry) .r14 ∧
      reg (Pid1Prov.savedIssueContext entry) .rdx = 1 ∧
      (Engine.syscallArguments entry.context).arg2.toNat = reg (Pid1Prov.savedIssueContext entry) .r14 ∧
      reg (Pid1Prov.savedIssueContext entry) .r14 = reg (Pid1Prov.savedIssueContext entry) .rsp + 15 ∧
      HeartbeatAt .sent h s (reg (Pid1Prov.savedIssueContext entry) .rbx) := by
  have mi := k.parts.machine
  have c : callers h ∈ socketChains := by simp [chain, socketChains]
  have row := (saved_rows k.st c k.found).1 ph
  obtain ⟨site, args, -, -⟩ := saved_site mi k.found k.carries
  rw [chain] at row
  simp only [wrapperRow] at row
  obtain ⟨lo, hi, r14, pre, -⟩ := row
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000ce ∧
      (Engine.syscallNumber entry.context).toNat = 0 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
    omega
  obtain ⟨rdi, rsi, rdx, nrRow, stage⟩ := pre (by omega)
  have small : reg (Pid1Prov.savedIssueContext entry) .rbx < 8 := by
    obtain ⟨id, -, sock, -⟩ := stage
    obtain ⟨f, hf, -⟩ := sockFd_target sock
    refine Nat.lt_of_not_le fun big => ?_
    have none := mi.fds.1.2.2.2.2.2.2.2.2 _ big
    rw [none] at hf; cases hf
  refine ⟨pcnr.1, BitVec.eq_of_toNat_eq pcnr.2, nrRow pcnr.1, ?_, rdi, rsi, rdx, ?_, r14, stage⟩
  · rw [args]
    show (BitVec.setWidth 32 ((Pid1Prov.savedIssueContext entry).get .rdi)).toNat = _
    rw [BitVec.toNat_setWidth]
    show reg (Pid1Prov.savedIssueContext entry) .rdi % 2^32 = _
    rw [rdi]; omega
  · rw [args]; exact rsi

/-- A connected heartbeat descriptor: the scalar read's descriptor fact and the peer. -/
theorem live_connected {s : KernelState} {fd id : Nat} {t : Task} (cur : s.external.current = some pid1)
    (row : s.external.task? pid1 = some t) (sock : SockFd s fd id) (peer : PeerFd s fd)
    (live : HeartbeatLive s fd) :
    ConnectedReadFd s.external fd ∧ ∃ f, descriptorFile? s pid1 fd = some f ∧ f.target = .socket id ∧
      installed.vsock.peer s f = some (3, 9000) := by
  obtain ⟨f, hf, tgt⟩ := sockFd_target sock
  obtain ⟨table, desc, htab, hdesc, hopen⟩ := descriptorFile_parts row hf
  obtain ⟨so, p, q, hso, conn⟩ := live f hf
  rw [tgt] at hso
  have tab : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, row, htab]
  have pe : installed.vsock.peer s f = some (p.cid.toNat, p.port.toNat) := by
    rw [vsock_peer_eq]
    simp [tgt, KernelData.socketForTarget?, show s.external.socket? id = some so from hso,
      LinuxUser.Socket.vsockState?, conn]
  refine ⟨⟨table, desc, f, id, so, p, q, tab, hdesc, hopen, tgt, hso, conn⟩, f, hf, tgt, ?_⟩
  rw [pe, peer.1 f hf _ pe]

theorem rsp_bss {h s task entry} (rb : Sub.Pid1Stack.Pid1RspBounds h s) (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) (v : BitVec 64)
    (pc : (entry.complete v).RIP.toNat = 0x4000d0) :
    BssByte (reg (entry.complete v) .rsp + 15) := by
  have ok := rb.syscalls task entry found carries v
  have range : Sub.Pid1Stack.rspRange 0x4000d0 = some (4487624, 4505496) := by decide +kernel
  obtain ⟨l, r⟩ := ok _ _ (by rw [pc]; exact range)
  show 0x408000 ≤ ((entry.complete v).get .rsp).toNat + 15 ∧
    ((entry.complete v).get .rsp).toNat + 15 - 0x408000 < 0x14c728
  omega

theorem toInt_one {v : BitVec 64} (pos : 0 < v.toInt) (le : v.toInt.toNat ≤ 1) : v = 1 := by
  have : v.toInt = (1 : BitVec 64).toInt := by
    have : (1 : BitVec 64).toInt = 1 := by decide
    omega
  exact BitVec.eq_of_toInt_eq this

/-- The reply to the carried read, with its descriptor facts. -/
theorem read_replied {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry)
    (live : HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx)) :
    ∃ id f, (Stage.sent id).Holds h ∧ SockFd s (reg (Pid1Prov.savedIssueContext entry) .rbx) id ∧
      PeerFd s (reg (Pid1Prov.savedIssueContext entry) .rbx) ∧
      descriptorFile? s pid1 (reg (Pid1Prov.savedIssueContext entry) .rbx) = some f ∧
      f.target = .socket id ∧ installed.vsock.peer s f = some (3, 9000) ∧
      ReadReplied s u es entry task (reg (Pid1Prov.savedIssueContext entry) .r14) 1 := by
  obtain ⟨-, nr, -, fdArg, -, -, rdx, bufArg, -, id, stage, sock, peer, _⟩ := read_setup k chain ph
  obtain ⟨site, args, -, -⟩ := saved_site k.parts.machine k.found k.carries
  subst saved; subst same
  obtain ⟨_, row, _⟩ := pendingSyscall_lookup call
  obtain ⟨conn, f, hf, tgt, peerOk⟩ := live_connected cur row sock peer live
  have rep := read_reply k.parts.machine call cur pend nr (fdArg ▸ conn) k.step
  have len : (Engine.syscallArguments call.entry.context).arg3.toNat = 1 := by
    rw [args]; exact rdx
  rw [bufArg, len] at rep
  exact ⟨id, f, stage, sock, peer, hf, tgt, peerOk, rep⟩

/-- The boot rows at the target of the reply to the carried read. -/
theorem read_outcome {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry)
    (live : HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx)) :
    CarriedOutcome (callers h) h s (.reply answers) u es entry := by
  obtain ⟨pc, nr, nrRow, fdEq, rdi, rsi, rdx, bufArg, r14, -⟩ := read_setup k chain ph
  obtain ⟨site, args, -, ret⟩ := saved_site k.parts.machine k.found k.carries
  obtain ⟨id, f, stage, sock, peer, hf, tgt, peerOk, rep⟩ :=
    read_replied k chain call cur pend same saved ph live
  have rb := k.parts.frames.2.1
  have found0 := k.found
  have carries0 := k.carries
  subst saved; subst same
  have nr0 : (Engine.syscallNumber call.entry.context).toNat = 0 := by rw [nr]; rfl
  have keep (v : BitVec 64) (r : X86.Syntax.Reg) (hr : r ≠ .rax) :
      reg (call.entry.complete v) r = reg (Pid1Prov.savedIssueContext call.entry) r := by
    simp only [reg]; rw [Sub.Kept.complete_regs call.entry v r hr]
  have pcRet (v : BitVec 64) : (call.entry.complete v).RIP.toNat = 0x4000d0 := by rw [ret v, pc]
  have sid : installed.vsock.socketId f = some id := by
    change (match f.target with | .socket sock => some sock | _ => none) = some id
    rw [tgt]
  have fileOf (r : Option Int) : (Edge.mk s (.reply answers) u es).callFile
      ⟨pid1, 0, Engine.syscallArguments call.entry.context, r⟩ = some f := by
    simp only [Edge.callFile]; rw [fdEq]; exact hf
  have onlyOf (kept : Kept s u) : LinuxUserProofs.VM.OnlyTask u pid1 := by
    intro t task' f'
    by_cases ne : t = pid1
    · exact ne
    · exact k.st.only t task' ((kept.others t ne).symm.trans f')
  have monitor {r : Option Int} (callEq : (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, 0, Engine.syscallArguments call.entry.context, r⟩)
      (out : es.filterMap installed.vsock.output = []) (kept : Kept s u) :
      (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase = .attest := by
    have obs := heartbeat_monitor (m := installed) (monAt installed h) callEq rfl (.inl rfl) (fileOf r) tgt
      peerOk sid k.st.phase (attest_phase k.st.phase).1 (attest_phase k.st.phase).2 (nsm_silent kept.nsm)
      (.inl out)
    exact K2a.phase_step (by rw [obs]) k.st.phase
  rw [chain]
  cases rep with
  | returned v bound events found current context kept bytes =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 0, Engine.syscallArguments call.entry.context, some v.toInt⟩ := by
      simp [Edge.call, cur, pend, found, context, write_rax, nr0]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    have scrub : Control.scrubContext u = some (call.entry.complete v) := by
      simp [Control.scrubContext, found, current, context, bind, Option.bind, guard, pure]
    have sk := sockFd_kept kept sock
    have pk := peerFd_kept kept peer
    have liveFd := livePeer_kept kept (show LivePeerFd s _ 9000 from ⟨f,id,hf,tgt,peerOk⟩)
    refine ⟨onlyOf kept, monitor callEq out kept, K2a.raw_step out, fun v' shown => ?_,
      fun task' f' ph' => ?_, fun task' wait f' ph' => ?_⟩
    · rw [scrub] at shown
      rw [← Option.some.inj shown]
      simp only [wrapperRow]
      refine ⟨by rw [pcRet]; decide, by rw [pcRet]; decide, ?_, fun p => absurd p (by rw [pcRet]; decide),
        fun _ => ⟨fun intr => ?_, fun one => ?_⟩⟩
      · rw [keep v .r14 (by decide), keep v .rsp (by decide)]; exact r14
      · rw [write_rax] at intr
        subst intr
        rw [keep _ .rbx (by decide)]
        exact ⟨id, (quiet_stage (h := h) callEq (by simp) (.inr (by first | rfl | decide +revert | simp | (simp; decide))) out stage).1, sk, pk, liveFd⟩
      · rw [write_rax] at one
        subst one
        obtain ⟨bs, mem, size⟩ := bytes (by decide)
        obtain ⟨b, rfl, gb⟩ := memory_one mem
        have bytesEq : returnedBytes ⟨s, .reply answers, u, es⟩
            ⟨pid1, 0, Engine.syscallArguments call.entry.context, some (1 : BitVec 64).toInt⟩
            (Engine.syscallArguments call.entry.context).arg2 = some (octets [b]) := by
          simp [returnedBytes, guard, bufArg]
          exact mem
        have st' := echo_stage (b := b) callEq rfl rfl (by rw [fileOf]; exact sid) rfl out bytesEq stage
        refine ⟨b, ?_, ?_, ?_⟩
        · rw [keep _ .rbx (by decide)]; exact ⟨id, st', sk, pk, liveFd⟩
        · rw [keep _ .r14 (by decide)]; exact gb
        · rw [keep _ .r14 (by decide), r14, ← keep 1 .rsp (by decide)]
          exact rsp_bss rb found0 carries0 1 (pcRet 1)
    · obtain rfl := Option.some.inj (found.symm.trans f'); cases ph'
    · obtain rfl := Option.some.inj (found.symm.trans f'); cases ph'
  | blocked t' wt events found phB kept =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 0, Engine.syscallArguments call.entry.context, none⟩ := by
      simp [Edge.call, cur, pend, found, phB, nr0]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    have st' := (quiet_stage (h := h) callEq (by simp) (.inr (by simp)) out stage).1
    refine ⟨onlyOf kept, monitor callEq out kept, K2a.raw_step out, ?_, ?_, ?_⟩
    · intro v shown
      rw [scrub_none_of_carries found (.inr (.inl ⟨wt, phB⟩))] at shown
      cases shown
    · intro task' f' ph'
      obtain rfl := Option.some.inj (found.symm.trans f')
      rw [phB] at ph'; cases ph'
    · intro task' wait f' ph'
      simp only [wrapperRow]
      exact ⟨by omega, by omega, r14, fun _ => ⟨rdi, rsi, rdx, fun _ => nrRow,
        ⟨id, st', sockFd_kept kept sock, peerFd_kept kept peer,
          livePeer_kept kept (show LivePeerFd s _ 9000 from ⟨f,id,hf,tgt,peerOk⟩)⟩⟩, fun p => absurd p (by omega)⟩

/-- The edge facts of the reply to a carried read: PID 1's call 0, the NSM log kept, and either the
heartbeat echo (`SocketAction.receive`) or no socket output and the socket history kept. -/
theorem read_edge {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry)
    (live : HeartbeatLive s (reg (Pid1Prov.savedIssueContext entry) .rbx)) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (SocketAction h ⟨s, .reply answers, u, es⟩ c ∨
        (es.filterMap installed.vsock.output = [] ∧
          socketHistory installed (history (h ++ [⟨s, .reply answers, u, es⟩])) =
            socketHistory installed (history h))) := by
  obtain ⟨-, nr, -, fdEq, -, -, -, bufArg, -, -⟩ := read_setup k chain ph
  obtain ⟨id, f, stage, -, -, hf, tgt, peerOk, rep⟩ := read_replied k chain call cur pend same saved ph live
  subst saved; subst same
  have nr0 : (Engine.syscallNumber call.entry.context).toNat = 0 := by rw [nr]; rfl
  have fileOf (r : Option Int) : (Edge.mk s (.reply answers) u es).callFile
      ⟨pid1, 0, Engine.syscallArguments call.entry.context, r⟩ = some f := by
    simp only [Edge.callFile]; rw [fdEq]; exact hf
  cases rep with
  | returned v bound events found current context kept bytes =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 0, Engine.syscallArguments call.entry.context, some v.toInt⟩ := by
      simp [Edge.call, cur, pend, found, context, write_rax, nr0]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    by_cases pos : 0 < v.toInt
    · obtain rfl := toInt_one pos bound
      obtain ⟨bs, mem, size⟩ := bytes (by decide)
      obtain ⟨b, rfl, -⟩ := memory_one mem
      obtain ⟨hist, -, -⟩ := stage
      refine ⟨_, callEq, rfl, rfl, kept.nsm, .inl (.receive id f b rfl (fileOf _) tgt peerOk rfl out ?_ ?_ ?_ ?_ ?_)⟩
      all_goals first
        | (show (socketHistory installed (history h)).creations = 1; rw [hist]; rfl)
        | (show (socketHistory installed (history h)).connected = true; rw [hist]; rfl)
        | (show (socketHistory installed (history h)).live = some id; rw [hist]; rfl)
        | (show (socketHistory installed (history h)).heartbeatWritten = octets [0xb7]; rw [hist]; rfl)
        | (simp [returnedBytes, guard, bufArg]; exact mem)
    · exact ⟨_, callEq, rfl, rfl, kept.nsm,
        .inr ⟨out, (quiet_stage (h := h) callEq (by simp) (.inr (by simpa using pos)) out stage).2⟩⟩
  | blocked t' wt events found phB kept =>
    have callEq : (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 0, Engine.syscallArguments call.entry.context, none⟩ := by
      simp [Edge.call, cur, pend, found, phB, nr0]
    have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
    exact ⟨_, callEq, rfl, rfl, kept.nsm, .inr ⟨out, (quiet_stage (h := h) callEq (by simp) (.inr (by simp)) out stage).2⟩⟩

end ProvableZdr.Gate.Proof.Boot.K2d
