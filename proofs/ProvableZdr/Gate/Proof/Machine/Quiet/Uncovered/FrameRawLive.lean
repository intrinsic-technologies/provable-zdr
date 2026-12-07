import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionRoute
import ProvableZdr.Gate.Contracts.Reply.SessionPackets
import ProvableZdr.Gate.Contracts.Reply.PacketSource

/-! # The session stream along the serving tail

At a frame CALL the history splits at the boot ingress edge `e` (`0x400b56`, `serving_tail`). Before
it the boot ledger holds: the session stream is empty and the monitor is in `.attest`
(`BootSite.ingress_state`). After it, each edge appends to the session stream exactly the stream
bytes the monitor counts (`counted`, peer `(3,5000)`): `raw_tail`.

Consumers: `frame_boundary` (`ParentFrameEvidence.lean`) and `frame_raw_quiet`
(`FrameRawQuiet.lean`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameRawLive
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The stream bytes of an edge whose call file has peer `(3,5000)` (`FrameIdle.peerOf`, unfolded),
joined as the monitor joins them (`Contracts.Reply.joinPackets`). -/
def counted (m : Model) (y : Edge) : ByteArray :=
  if (y.call.bind (y.callFile ·)).bind (m.vsock.peer y.before) = some (3,5000) then
    Contracts.Reply.joinPackets ((y.events.filterMap m.vsock.output).filterMap fun
      | .stream _ bs => some bs
      | _ => none)
  else .empty

set_option quotPrecheck false
local notation "EmitOp" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit
local notation "Acquire" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire
local notation "AppendOps" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append
local notation "ValidBefore" => privconst% ProvableZdr.Gate.Contracts.Reply.SessionPackets ProvableZdr.Gate.Contracts.Reply.valid_before_ops
local notation "SessionOps" => privconst% ProvableZdr.Gate.Contracts.Reply.SessionPackets ProvableZdr.Gate.Contracts.Reply.session_ops
local notation "RoutedPackets" => privconst% ProvableZdr.Gate.Contracts.Reply.SessionPackets ProvableZdr.Gate.Contracts.Reply.routed_packets

/-- A copy of `Sub.Kept.inv_after_split` (private in `R14Steps.lean`), as in `AttestIoctl.Key.Public`. -/
theorem inv_after {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed (front ++ [e]) e.after c := by
  obtain ⟨_, path⟩ := CallSetup.last_segment (e := e) (split ▸ inv.reached)
  cases back with
  | nil =>
    cases path
    exact ⟨w, by simpa [split] using inv⟩
  | cons nxt rest =>
    have eqAfter : e.after = nxt.before := by cases path; rfl
    have hsplit : h = (front ++ [e]) ++ nxt :: rest := by simp [split]
    obtain ⟨v, arch⟩ := inv.prefix (front ++ [e]).length nxt (by simp [hsplit])
    have takeEq : h.take (front ++ [e]).length = front ++ [e] := by rw [hsplit, List.take_left]
    rw [eqAfter]
    exact ⟨v, takeEq ▸ arch⟩

/-- An edge without VSOCK operations keeps the session stream. -/
theorem raw_quiet_edge {h : List Edge} {e : Edge}
    (quiet : e.events.filterMap installed.vsock.output = []) :
    rawAt installed (h ++ [e]) = rawAt installed h := by
  simp [rawAt, vsockOut, List.flatMap_append, quiet]

/-- The peer of an open file depends only on its target. -/
theorem peer_target (s : KernelState) {f g : OpenFile} (same : f.target = g.target) :
    installed.vsock.peer s f = installed.vsock.peer s g := by
  rw [LinuxLemmas.peer_eq, LinuxLemmas.peer_eq]
  change ((do
    let a ← s.external.socketForTarget? f.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat,remote.port.toNat)) : Option (Nat × Nat)) = (do
    let a ← s.external.socketForTarget? g.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat,remote.port.toNat))
  rw [same]

/-- An open file with socket id `id` targets that socket. -/
theorem socket_target {f : OpenFile} {id : Nat} (sock : installed.vsock.socketId f = some id) :
    f.target = .socket id := by
  change (match f.target with | .socket n => some n | _ => none) = some id at sock
  cases which : f.target <;> simp_all

/-- In the second socket lifetime, an edge's socket-history acquisition changes nothing unless it
invalidates the history (a third `socket` call). -/
theorem acquire_same (m : Model) (past : SocketHistory) (e : Edge) {id : Nat}
    (live : past.live = some id) (two : past.creations = 2) (ok : (Acquire m past e).valid = true) :
    Acquire m past e = past := by
  cases ec : e.call with
  | none => simp [Contracts.Reply.socketAcquire_def, ec, Id.run, pure]
  | some c =>
    by_cases nr : c.nr = 41
    · exfalso
      cases rc : c.result with
      | none => simp [Contracts.Reply.socketAcquire_def, ec, nr, rc, live, Id.run, pure] at ok
      | some n =>
        by_cases pos : n ≥ 0
        · simp [Contracts.Reply.socketAcquire_def, ec, nr, rc, pos, live, Id.run, pure] at ok
        · simp [Contracts.Reply.socketAcquire_def, ec, nr, rc, pos, live, Id.run, pure] at ok
    · simp [Contracts.Reply.socketAcquire_def, ec, nr, two, Id.run, pure]

/-- The observed operations of one edge in the second socket lifetime: none, or (as PID 1) streams
on the live socket followed by at most its close (`SessionPackets.session_ops` for any actor). -/
theorem edge_ops (e : Edge) (ops : List SocketOp) (s : SocketHistory) (id : Nat)
    (live : s.live = some id) (connected : s.connected = true) (second : s.creations = 2)
    (ok : (ops.foldl (EmitOp e) s).valid = true) :
    ∃ chunks : List ByteArray, ∃ closed : Bool, (ops = [] ∨ e.actor = some pid1) ∧
      ops = chunks.map (SocketOp.stream id ·) ++ (if closed then [SocketOp.close id] else []) := by
  by_cases actor : e.actor = some pid1
  · obtain ⟨chunks, closed, eq⟩ := SessionOps ops s id actor live connected second ok
    exact ⟨chunks, closed, .inr actor, eq⟩
  · have nil : ops = [] := by
      cases ops with
      | nil => rfl
      | cons op ops =>
        exfalso
        have one := ValidBefore e ops (EmitOp e s op) ok
        have off : (e.actor == some pid1) = false := by simpa using actor
        cases op <;> simp [Contracts.Reply.socketOp_def, Id.run, pure, bind, off, second] at one
    exact ⟨[], false, .inl nil, by simp [nil]⟩

/-- The stream payloads of `chunks` followed by at most a close. -/
theorem stream_payloads (id : Nat) (chunks : List ByteArray) (closed : Bool) :
    ((chunks.map (SocketOp.stream id ·) ++ (if closed then [SocketOp.close id] else [])).filterMap fun
      | .stream _ bs => some bs
      | _ => none) = chunks := by
  induction chunks with
  | nil => cases closed <;> rfl
  | cons x xs ih => simpa using ih

/-- One edge on the serving tail appends exactly its counted bytes to the session stream. -/
theorem raw_step {g : List Edge} {y : Edge} {ch : SessionFd}
    (sockets : (socketHistory installed (history g)).valid = true)
    (sockets' : (socketHistory installed (history (g ++ [y]))).valid = true)
    (routed : Routed ch g) (live : ch.live installed y.before)
    (valid : (monAt installed (g ++ [y])).valid = true) :
    rawAt installed (g ++ [y]) = rawAt installed g ++ counted installed y := by
  obtain ⟨connected, live0, two⟩ := Contracts.Wire.SocketRoute.live_session_socket installed g sockets routed
  rw [AppendOps] at sockets'
  have same := acquire_same installed _ y live0 two (ValidBefore y _ _ sockets')
  rw [same] at sockets'
  obtain ⟨chunks, closed, who, ops⟩ := edge_ops y _ _ ch.socket live0 connected two sockets'
  have raw : rawAt installed (g ++ [y]) = rawAt installed g ++ Contracts.Reply.joinPackets chunks := by
    rcases who with none | actor
    · have empty : chunks = [] := by
        rw [none] at ops
        cases chunks with
        | nil => rfl
        | cons x xs => simp at ops
      rw [raw_quiet_edge none, empty]
      simp [Contracts.Reply.joinPackets]
    · simpa only [rawAt,vsockOut,history,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,actor,ops] using RoutedPackets (vsockOut installed.vsock (history g)) routed chunks closed
  rw [raw]
  congr 1
  cases chunks with
  | nil =>
    unfold counted
    split
    · rw [ops, stream_payloads]
    · rfl
  | cons x xs =>
    have mem : SocketOp.stream ch.socket x ∈ y.events.filterMap installed.vsock.output := by
      rw [ops]; simp
    have actor : y.actor = some pid1 := by
      rcases who with none | actor
      · rw [none] at mem; cases mem
      · exact actor
    obtain ⟨c, file, seen, _, fileAt⟩ := Contracts.Reply.stream_file valid actor mem
    have target := Contracts.Reply.stream_target valid seen fileAt mem
    obtain ⟨_, chFile, _, sock, peer⟩ := live
    have peerOf : (y.call.bind (y.callFile ·)).bind (installed.vsock.peer y.before) = some (3,5000) := by
      rw [seen]
      simp only [Option.bind_some, fileAt]
      rw [peer_target y.before (target.trans (socket_target sock).symm)]
      exact peer
    unfold counted
    simp only [peerOf, ↓reduceIte]
    rw [ops, stream_payloads]

/-- At a frame CALL: the boot prefix ends at the ingress edge `e` with an empty session stream and
the monitor in `.attest`, and every later edge appends its counted bytes. -/
theorem raw_tail {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ (∃ j, e.decision = .run j) ∧ Control.selected e.before ∧
      e.before.RIP = 0x400b56 ∧ rawAt installed (pre ++ [e]) = .empty ∧
      (monAt installed pre).session.phase = .attest ∧
      ∀ a y b, tail = a ++ y :: b → (monAt installed (pre ++ e :: a ++ [y])).valid = true →
        rawAt installed (pre ++ e :: a ++ [y]) = rawAt installed (pre ++ e :: a) ++ counted installed y := by
  obtain ⟨pre,e,tail,ch,cut,⟨j,dec⟩,sel0,pc,_,_,_,_,_,_,edges⟩ :=
    serving_tail activationRoute servingOutputs inv src sel (frame_on_row inv src sel run on target)
  obtain ⟨_,prior⟩ := Sub.Pid1FdSources.inv_at inv cut
  have source0 := Sub.Kept.src_prefix src cut
  have pcNat : e.before.RIP.toNat = 0x400b56 := by rw [pc]; rfl
  have boot := BootSite.ingress_state prior source0 sel0 pcNat
  have step0 : Engine.step P e.before (.run j) = .next e.after e.events := by
    rw [← dec]; exact Sub.Pid1FdSources.step_at inv cut
  have quiet0 : e.events.filterMap installed.vsock.output = [] :=
    SessionOutputs.run_quiet source0.machine step0 (by simpa [Edge.actor] using sel0.1)
  refine ⟨pre, e, tail, cut, ⟨j,dec⟩, sel0, pc, ?_, boot.phase, ?_⟩
  · rw [raw_quiet_edge quiet0]; exact boot.session
  · intro a y b eq valid
    obtain ⟨⟨_, edge⟩, routed⟩ := edges a y b eq
    have split : h = (pre ++ e :: a) ++ y :: b := by rw [cut, eq]; simp
    obtain ⟨_, after⟩ := inv_after inv split
    exact raw_step edge.inv.endpoint.channels.sockets after.endpoint.channels.sockets routed edge.before valid

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameRawLive
