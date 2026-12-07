import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.SessionPeer
import ProvableZdr.Gate.Contracts.Wire.ReadResumeStep
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Quiet
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallSocket
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectReply
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectStages
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectResume

/-! # Boot ledger: edges while PID 1 carries `connect` (0x4001e0) from either `boot::connect` -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- The connect wrapper's row (`wrapperRow [0x400542, c, 0x40000a]`) as a function of `c`. -/
def connRow (c : Nat) (mode : Mode) (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  let pc := ctx.RIP.toNat
  let rax := ctx.get .rax
  let nr := fun (sys : Nat) (n : Nat) => pc = sys → reg ctx .rax = n
  let second := c == 0x400ac9
  let port := if second then 5000 else 9000
  (c = 0x400aa7 ∨ c = 0x400ac9) ∧ 0x4001e0 ≤ pc ∧ pc ≤ 0x4001f5 ∧ reg32 ctx .rbp = port ∧
  ∃ id, SockFd s (reg ctx .rbx) id ∧
  (pc ≤ 0x4001f3 → reg ctx .rdi = reg ctx .rbx ∧
    (mode.blocked? = false → SockaddrPart s (reg ctx .rsi) port 16) ∧
    (0x4001e5 ≤ pc → reg ctx .rdx = 16) ∧ nr 0x4001f3 0x2a ∧
    (((if second then Stage.session id else Stage.created id).Holds h ∧
      mode.blocked? = false ∧ FreshSocket s.external id) ∨
      (mode.blocked? = true ∧ (if second then Stage.sessionConnected id else Stage.connected id).Holds h ∧
        (second = false → TargetFd s (reg ctx .rdi)) ∧ (second = true → PeerFd s (reg ctx .rdi) 5000)))) ∧
  (pc = 0x4001f5 → rax.msb = false →
    (if second then Stage.sessionConnected id else Stage.connected id).Holds h ∧
      ConnectPeer second s (reg ctx .rbx))

theorem wrapperRow_connect {c mode h s ctx} (hc : c = 0x400aa7 ∨ c = 0x400ac9) :
    wrapperRow [0x400542, c, 0x40000a] mode h s ctx ↔ connRow c mode h s ctx := by
  rcases hc with rfl | rfl <;> exact Iff.rfl

theorem socketForTarget_of_sockets {s u : KernelState} (socks : u.external.sockets = s.external.sockets)
    (t : OpenTarget) : u.external.socketForTarget? t = s.external.socketForTarget? t := by
  cases t <;> simp [KernelData.socketForTarget?, KernelData.socket?, socks]

/-- Descriptor `fd` of PID 1 whose socket is connecting to (3, 9000) satisfies `PeerFd`. -/
theorem peerFd_connecting {u : KernelState} {fd port : Nat}
    (conn : ∀ f, descriptorFile? u pid1 fd = some f → ∀ sock, u.external.socketForTarget? f.target = some sock →
      ∃ peer : LinuxUser.Socket.VsockAddress, sock.vsockState? = some (.connecting peer) ∧
        peer.cid.toNat = 3 ∧ peer.port.toNat = port) : PeerFd u fd port := by
  refine ⟨fun f hf p hp => ?_, fun f hf sock peer hs hv => ?_⟩
  · rw [vsock_peer_eq] at hp
    cases hs : u.external.socketForTarget? f.target with
    | none => simp [hs] at hp
    | some sock =>
      obtain ⟨pe, st, -, -⟩ := conn f hf sock hs
      simp [hs, st] at hp
  · obtain ⟨pe, st, c3, p9⟩ := conn f hf sock hs
    rw [st] at hv
    cases hv
    rw [c3, p9]

/-- The common facts of the reply to a carried `connect`. -/
theorem connect_setup {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ cm id r, (cm = 0x400aa7 ∨ cm = 0x400ac9) ∧ callers h = [0x400542, cm, 0x40000a] ∧
      connRow cm (.inCall false) h s (Pid1Prov.savedIssueContext entry) ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4001f3 ∧
      (∀ v, (entry.complete v).RIP.toNat = 0x4001f5) ∧
      SockFd s (reg (Pid1Prov.savedIssueContext entry) .rbx) id ∧
      (if cm == 0x400ac9 then Stage.session id else Stage.created id).Holds h ∧ FreshSocket s.external id ∧
      K2c.ConnectReplied s u es entry task (reg (Pid1Prov.savedIssueContext entry) .rbx) id
        (if cm == 0x400ac9 then 5000 else 9000) ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨pid1, 42, Engine.syscallArguments entry.context, r⟩ := by
  have mi := k.parts.machine
  have cs : callers h ∈ socketChains := by rcases chain with cc | cc <;> simp [cc, socketChains]
  obtain ⟨cm, cmOk, cc⟩ : ∃ cm, (cm = 0x400aa7 ∨ cm = 0x400ac9) ∧ callers h = [0x400542, cm, 0x40000a] := by
    rcases chain with cc | cc
    · exact ⟨_, .inl rfl, cc⟩
    · exact ⟨_, .inr rfl, cc⟩
  have row0 := (saved_rows k.st cs k.found).1 ph
  rw [cc] at row0
  have row := (wrapperRow_connect cmOk).mp row0
  obtain ⟨site, -, -, ret⟩ := K2d.saved_site mi k.found k.carries
  have row' := row
  dsimp only [connRow] at row'
  obtain ⟨-, lo, hi, -, id, sfd, pre, -⟩ := row'
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4001f3 ∧
      (Engine.syscallNumber entry.context).toNat = 42 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at site
    omega
  obtain ⟨rdiRow, sa, rdxRow, -, stage⟩ := pre (by omega)
  subst saved
  subst same
  have nr : Engine.syscallNumber call.entry.context = 42 := BitVec.eq_of_toNat_eq pcnr.2
  have portOk : (if (cm == 0x400ac9) = true then 5000 else 9000) = 9000 ∨
      (if (cm == 0x400ac9) = true then 5000 else 9000) = 5000 := by
    split <;> simp
  have rep := K2c.connect_reply mi call cur pend nr sfd (by exact rdiRow) (by exact rdxRow (by omega))
    (sa rfl) portOk k.step
  obtain ⟨r0, callEq⟩ : ∃ r0, (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, (Engine.syscallNumber call.entry.context).toNat,
        Engine.syscallArguments call.entry.context, r0⟩ :=
    ⟨_, by simp only [Edge.call, cur, bind, Option.bind, pend, pure]; rfl⟩
  obtain ⟨initial, _, fresh⟩ := stage.resolve_right (fun h => Bool.noConfusion h.1)
  refine ⟨cm, id, r0, cmOk, cc, row, pcnr.1, fun v => by rw [ret v, pcnr.1], sfd, initial, fresh, rep, ?_⟩
  rw [callEq, pcnr.2]

/-- The reply to the pending call (`Syscalls.execute`, then `completeSyscall`). -/
theorem reply_connect {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    CarriedOutcome (callers h) h s (.reply answers) u es entry := by
  obtain ⟨cm, id, r, cmOk, cc, row, pc, ret, sfd, stage, fresh, rep, callEq⟩ :=
    connect_setup k chain call cur pend same saved ph
  have row' := row
  dsimp only [connRow] at row'
  obtain ⟨-, lo, hi, rbpRow, _id0, _sf0, pre, -⟩ := row'
  obtain ⟨rdiRow, -, rdxRow, nrRow, -⟩ := pre (by omega)
  have actor : (Edge.mk s (.reply answers) u es).actor = some pid1 := by simp [Edge.actor, cur]
  have obsOf : ∀ out : List SocketOp, es.filterMap installed.vsock.output = out →
      (out = [] ∨ out = [.connect id 3 (if (cm == 0x400ac9) = true then 5000 else 9000) false]) →
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests →
      (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase = .attest ∧
        rawAt installed (h ++ [⟨s, .reply answers, u, es⟩]) = rawAt installed h := by
    rintro out ho which nsm
    subst ho
    have outs : es.filterMap installed.vsock.output = [] ∨
        (∃ id port, es.filterMap installed.vsock.output = [.connect id 3 port false]) ∨
        ∃ id, es.filterMap installed.vsock.output = [.close id] := by
      rcases which with o | o
      · exact .inl o
      · exact .inr (.inl ⟨_, _, o⟩)
    have obs := socket_control_monitor callEq rfl (.inr (.inl rfl)) k.st.phase
      (attest_phase k.st.phase).1 (nsm_silent nsm) outs
    refine ⟨K2a.phase_step (by rw [obs]) k.st.phase, ?_⟩
    rcases which with o | o
    · exact K2a.raw_step o
    · exact K2c.raw_connect o
  have onlyOf : (∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t) →
      LinuxUserProofs.VM.OnlyTask u pid1 := by
    intro others t task' f
    by_cases ne : t = pid1
    · exact ne
    · exact k.st.only t task' ((others t ne).symm.trans f)
  cases rep with
  | returns v msb found current context others nsm fds out =>
    obtain ⟨phase, session⟩ := obsOf _ rfl out nsm
    refine ⟨onlyOf others, phase, session, ?_, ?_, ?_⟩
    · intro v' shown
      have scrub : Control.scrubContext u = some (entry.complete v) := by
        simp [Control.scrubContext, found, current, context, bind, Option.bind, guard, pure]
      rw [scrub] at shown
      rw [← Option.some.inj shown, cc]
      apply (wrapperRow_connect cmOk).mpr
      dsimp only [connRow]
      have rip := ret v
      have rbp := Sub.Kept.complete_regs entry v .rbp (by decide)
      have rbx := Sub.Kept.complete_regs entry v .rbx (by decide)
      have rax : (entry.complete v).get .rax = v := by
        simp [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]
      refine ⟨cmOk, by omega, by omega, ?_, id, ?_, fun p => absurd p (by omega), fun _ m => ?_⟩
      · simp only [reg32] at rbpRow ⊢
        rw [rbp]; exact rbpRow
      · simp only [reg, rbx]
        unfold SockFd
        rw [fds]; exact sfd
      · rw [rax, msb] at m
        exact absurd m (by decide)
    · intro task' f ph'
      obtain rfl := Option.some.inj (found.symm.trans f)
      cases ph'
    · intro task' wait f ph'
      obtain rfl := Option.some.inj (found.symm.trans f)
      cases ph'
  | blocked t' wt found tph others nsm fds out =>
    obtain ⟨phase, session⟩ := obsOf _ rfl
      (by rcases out with ⟨o, -⟩ | ⟨o, -⟩
          · exact .inl o
          · exact .inr o) nsm
    refine ⟨onlyOf others, phase, session, ?_, ?_, ?_⟩
    · intro v' shown
      rw [scrub_none_of_carries found (.inr (.inl ⟨wt, tph⟩))] at shown
      cases shown
    · intro task' f ph'
      obtain rfl := Option.some.inj (found.symm.trans f)
      rw [tph] at ph'
      cases ph'
    · intro task' wait f ph'
      rw [cc]
      apply (wrapperRow_connect cmOk).mpr
      dsimp only [connRow]
      have sfdU : SockFd u (reg (Pid1Prov.savedIssueContext entry) .rbx) id := by
        unfold SockFd
        rw [fds]; exact sfd
      refine ⟨cmOk, lo, hi, rbpRow, id, sfdU, fun _ => ⟨rdiRow, fun b => by simp [Mode.blocked?] at b,
        rdxRow, nrRow, ?_⟩, fun p => absurd p (by omega)⟩
      rcases out with ⟨_, _, incompatible⟩ | ⟨o, conn⟩
      · exact (incompatible fresh).elim
      · refine .inr ⟨rfl, K2c.connect_stage _ callEq rfl actor o stage, ?_, ?_⟩
        all_goals intro h2
        all_goals
          rw [rdiRow]
          apply peerFd_connecting
          intro f hf sock hs
          obtain ⟨peer, st', c3, pp⟩ := conn f hf sock hs
          simp only [h2] at pp
          exact ⟨peer, st', c3, pp⟩

/-- The edge facts of the reply to a carried `connect`: the edge records PID 1's call 42, keeps
the NSM log, and is either the measured connect (`SocketAction.connect`) or emits nothing and
keeps the socket history. -/
theorem connect_edge_facts {h s w answers u es task entry}
    (k : Carried h s w (.reply answers) u es task entry) (chain : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a])
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call) (same : call.task = task)
    (saved : call.entry = entry) (ph : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 42 ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (SocketAction h ⟨s, .reply answers, u, es⟩ c ∨
        (es.filterMap installed.vsock.output = [] ∧
          socketHistory installed (history (h ++ [⟨s, .reply answers, u, es⟩])) =
            socketHistory installed (history h))) := by
  obtain ⟨cm, id, r, cmOk, cc, row, pc, ret, sfd, stage, fresh, rep, callEq⟩ :=
    connect_setup k chain call cur pend same saved ph
  have facts : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (es.filterMap installed.vsock.output = [] ∨
        es.filterMap installed.vsock.output = [.connect id 3 (if (cm == 0x400ac9) = true then 5000 else 9000) false]) := by
    cases rep with
    | returns v msb found current context others nsm fds out => exact ⟨nsm, out⟩
    | blocked t' wt found tph others nsm fds out =>
      refine ⟨nsm, ?_⟩
      rcases out with ⟨o, -⟩ | ⟨o, -⟩
      · exact .inl o
      · exact .inr o
  obtain ⟨nsm, out⟩ := facts
  refine ⟨_, callEq, rfl, rfl, nsm, ?_⟩
  rcases out with o | o
  · exact .inr ⟨o, K2c.connect_history_quiet callEq rfl o⟩
  · left
    obtain ⟨hist, chan, -⟩ := stage
    refine .connect (cm == 0x400ac9) id rfl o ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (show (channels (vsockOut installed.vsock (history h))).active.lookup id = none
         rw [chan]; cases (cm == 0x400ac9) <;> rfl)
      | (show (channels (vsockOut installed.vsock (history h))).connects = _
         rw [chan]; cases (cm == 0x400ac9) <;> rfl)
      | (intro h2; show (channels (vsockOut installed.vsock (history h))).heartbeat = _
         rw [chan, h2]; rfl)
      | (show (socketHistory installed (history h)).creations = _
         rw [hist]; cases (cm == 0x400ac9) <;> rfl)
      | (show (socketHistory installed (history h)).live = _
         rw [hist]; cases (cm == 0x400ac9) <;> rfl)
      | (show (socketHistory installed (history h)).connected = _
         rw [hist]; cases (cm == 0x400ac9) <;> rfl)

/-- The facts a resume of the carried `connect` starts from. -/
theorem resume_setup {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry) (chain : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a])
    (ph : task.phase = .blocked entry wait) :
    ∃ cm file r, (cm = 0x400aa7 ∨ cm = 0x400ac9) ∧ callers h = [0x400542, cm, 0x40000a] ∧
      connRow cm (.inCall true) h s (Pid1Prov.savedIssueContext entry) ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4001f3 ∧
      (∀ v, (entry.complete v).RIP.toNat = 0x4001f5) ∧
      wait = .socket (.vsock (.connect file)) ∧
      (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1, 42, Engine.syscallArguments entry.context, r⟩ := by
  have cs : callers h ∈ socketChains := by rcases chain with cc | cc <;> simp [cc, socketChains]
  obtain ⟨cm, cmOk, cc⟩ : ∃ cm, (cm = 0x400aa7 ∨ cm = 0x400ac9) ∧ callers h = [0x400542, cm, 0x40000a] := by
    rcases chain with cc | cc
    · exact ⟨_, .inl rfl, cc⟩
    · exact ⟨_, .inr rfl, cc⟩
  have row0 := (saved_rows k.st cs k.found).2 wait ph
  rw [cc] at row0
  have row := (wrapperRow_connect cmOk).mp row0
  obtain ⟨site, -, -, ret⟩ := K2d.saved_site k.parts.machine k.found k.carries
  have row' := row
  dsimp only [connRow] at row'
  obtain ⟨-, lo, hi, -⟩ := row'
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4001f3 ∧
      (Engine.syscallNumber entry.context).toNat = 42 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at site
    omega
  have nr' : Engine.syscallNumber entry.context = 42 := BitVec.eq_of_toNat_eq pcnr.2
  have args := k.parts.stop.pid1WaitArgs k.found ph
  have shape : ∃ file, wait = .socket (.vsock (.connect file)) := by
    cases wait with
    | socket sw =>
      cases sw with
      | vsock vw =>
        cases vw with
        | connect file => exact ⟨file, rfl⟩
        | send it =>
          have one := k.parts.machine.pid1Ctx.blocked_send_number k.found ph
          omega
        | _ => simp_all [Extra.KernelStop.ParentWaitArgs]
    | _ => simp_all [Extra.KernelStop.ParentWaitArgs]
  obtain ⟨file, rfl⟩ := shape
  obtain ⟨r0, callEq⟩ : ∃ r0, (Edge.mk s (.resume pid1 answers) u es).call =
      some ⟨pid1, (Engine.syscallNumber entry.context).toNat, Engine.syscallArguments entry.context, r0⟩ :=
    ⟨_, by simp only [Edge.call, k.found, ph, bind, Option.bind, pure]; rfl⟩
  exact ⟨cm, file, r0, cmOk, cc, row, pcnr.1, fun v => by rw [ret v, pcnr.1], rfl, by rw [callEq, pcnr.2]⟩

/-- The boot socket's descriptor retains the connect wait's file across release. -/
theorem resume_held {h s w answers u es task entry file}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (ph : task.phase = .blocked entry (.socket (.vsock (.connect file)))) :
    ∀ kd : KernelData, kd.fileTables = s.external.fileTables → kd.openFileHeld file = true := by
  obtain ⟨opened,id,_,_,fileRow,target,_,_,_⟩ := K2c.retry_source k.parts.stop k.found ph
  obtain ⟨fd,atFd⟩ := k.socketStorage.2 file opened id fileRow target
  simp only [Extra.KernelStop.Pid1SocketFiles.slot,k.found,Option.bind_some,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atFd
  obtain ⟨table,tableAt,desc,slot,eq⟩ := atFd
  have retains : Contracts.Wire.DescriptorRetains s.external file :=
    ⟨task.fileTable,table,fd,desc,tableAt,slot,eq⟩
  exact fun kd same => (retains.of_tables same).held

/-- The resume of the blocked call (`Syscalls.resume`). -/
theorem resume_connect {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry) (chain : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry := by
  obtain ⟨cm, file, r, cmOk, cc, row, pc, ret, rfl, callEq⟩ := resume_setup k chain ph
  obtain ⟨esNil, fin⟩ := K2c.connect_resume_end k.parts.stop k.parts.machine k.found ph
    (resume_held k ph) k.step
  obtain ⟨nsm, others, fds, «ends»⟩ := K2c.stepEnd_view k.found fin
  have out : es.filterMap installed.vsock.output = [] := by rw [esNil]; rfl
  have obs := socket_control_monitor callEq rfl (.inr (.inl rfl)) k.st.phase
    (attest_phase k.st.phase).1 (nsm_silent nsm) (.inl out)
  have only : LinuxUserProofs.VM.OnlyTask u pid1 := by
    intro t task' f
    by_cases ne : t = pid1
    · exact ne
    · exact k.st.only t task' ((others t ne).symm.trans f)
  have row' := row
  dsimp only [connRow] at row'
  obtain ⟨-, lo, hi, rbpRow, id, sfd, pre, -⟩ := row'
  obtain ⟨rdiRow, -, rdxRow, nrRow, stage⟩ := pre (by omega)
  have sfdU : SockFd u (reg (Pid1Prov.savedIssueContext entry) .rbx) id := by
    unfold SockFd
    rw [fds]; exact sfd
  refine ⟨only, K2a.phase_step (by rw [obs]) k.st.phase, K2a.raw_step out, ?_, ?_, ?_⟩
  all_goals rcases «ends» with ⟨found, socks⟩ | ⟨value, restart, found, same, connected⟩
  · intro v' shown
    rw [scrub_none_of_carries found (.inr (.inl ⟨_, rfl⟩))] at shown
    cases shown
  · intro v' shown
    have scrub : Control.scrubContext u = some (entry.complete value) := by
      simp [Control.scrubContext, found, bind, Option.bind, pure]
    rw [scrub] at shown
    rw [← Option.some.inj shown, cc]
    apply (wrapperRow_connect cmOk).mpr
    dsimp only [connRow]
    have rip := ret value
    have rbp := Sub.Kept.complete_regs entry value .rbp (by decide)
    have rbx := Sub.Kept.complete_regs entry value .rbx (by decide)
    have rax : (entry.complete value).get .rax = value := by
      simp [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]
    refine ⟨cmOk, by omega, by omega, ?_, id, ?_, fun p => absurd p (by omega), fun _ m => ?_⟩
    · simp only [reg32] at rbpRow ⊢
      rw [rbp]; exact rbpRow
    · simp only [reg, rbx]; exact sfdU
    · rw [rax] at m
      have socks := same m
      rcases stage with ⟨_, conflict, _⟩ | ⟨-, st, tf, sessionTarget⟩
      · cases conflict
      · refine ⟨K2c.connect_stage_quiet callEq rfl out st, ?_, ?_⟩
        · intro h2
          simp only [reg, rbx]
          have target := tf h2
          rw [rdiRow] at target
          exact ⟨PeerFd.transport (fds _) (socketForTarget_of_sockets socks) target,
            LivePeerFd.transport (fds _) (socketForTarget_of_sockets socks)
              (k.connectLive (connected m) sfd target)⟩
        · intro h2
          simp only [reg, rbx]
          apply LivePeerFd.transport (fds _) (socketForTarget_of_sockets socks)
          have target := sessionTarget h2
          rw [rdiRow] at target
          exact k.connectLive (connected m) sfd target
  · intro task' f ph'
    obtain rfl := Option.some.inj (found.symm.trans f)
    cases ph'
  · intro task' f ph'
    obtain rfl := Option.some.inj (found.symm.trans f)
    cases ph'
  · intro task' wait' f ph'
    rw [cc]
    apply (wrapperRow_connect cmOk).mpr
    dsimp only [connRow]
    refine ⟨cmOk, lo, hi, rbpRow, id, sfdU, fun _ => ⟨rdiRow, fun b => by simp [Mode.blocked?] at b,
      rdxRow, nrRow, ?_⟩, fun p => absurd p (by omega)⟩
    rcases stage with ⟨_, conflict, _⟩ | ⟨-, st, tf, sessionTarget⟩
    · cases conflict
    · exact .inr ⟨rfl, K2c.connect_stage_quiet callEq rfl out st, fun h2 =>
        PeerFd.transport (fds _) (socketForTarget_of_sockets socks) (tf h2), fun h2 =>
        PeerFd.transport (fds _) (socketForTarget_of_sockets socks) (sessionTarget h2)⟩
  · intro task' wait' f ph'
    obtain rfl := Option.some.inj (found.symm.trans f)
    cases ph'

/-- Carried-call step lemma for `bootLedger_step`. -/
theorem outcome_connect {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (chain : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a]) :
    CarriedOutcome (callers h) h s d u es entry := by
  have c : callers h ∈ socketChains := by
    simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false]
    first | (rcases chain with c | c <;> simp [c]) | simp [chain]
  refine outcome_by_turn k c ?_ ?_
  · rintro answers call rfl cur pend same saved ph
    exact reply_connect k chain call cur pend same saved ph
  · rintro answers wait rfl ph off
    exact resume_connect k chain ph off

end ProvableZdr.Gate.Proof.Boot
