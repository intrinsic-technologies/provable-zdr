import LinuxUserProofs.Process.NetworkFrame

/-! # Network-decision frame lemmas (lean-x86)

In lean-x86 (minimal AF_VSOCK socket table), a network decision applies a single
`k.modifySocket id event.effect`: it modifies only the socket table, notifies no epoll instance,
and emits no events. This module provides `networkUpdate`, `networkResult_preserves`,
`network_frame`, `network_file`, and `network_endpoints` over `EngineProjection.networkResult`
for the gate frame proofs. -/

namespace ProvableZdr.Gate.LinuxLemmas.Fvpl

open LinuxUser LinuxUserProofs

/-- One socket update of a network decision: the addressed socket takes `f` of its old value.
Every other kernel field, the open-file descriptions and epoll instances included, is untouched. -/
def networkUpdate (k : KernelData) (id : SocketId) (f : LinuxUser.Socket → LinuxUser.Socket) :
    KernelData :=
  k.modifySocket id f

/-- A network decision is one socket update. -/
theorem networkResult_eq (k : KernelData) (id : SocketId) (event : LinuxUser.Socket.NetworkEvent) :
    EngineProjection.networkResult k id event = networkUpdate k id event.effect := rfl

/-- Lift an invariant of each socket update to a whole network event. -/
theorem networkResult_preserves {P : KernelData → Prop} (k : KernelData) (id event)
    (initial : P k) (one : ∀ k id f, P k → P (networkUpdate k id f)) :
    P (EngineProjection.networkResult k id event) :=
  one k id event.effect initial

/-- The update preserves the task and process records, address spaces, backing, pipes, descriptor
tables and open-file descriptions. Only the socket table differs. -/
theorem network_frame (k : KernelData) (id f) :
    networkUpdate k id f =
      {k with
        sockets := (networkUpdate k id f).sockets
        openFiles := (networkUpdate k id f).openFiles} := rfl

/-- The update leaves the open-file table unchanged. -/
theorem network_openFiles (k : KernelData) (id f) : (networkUpdate k id f).openFiles = k.openFiles :=
  rfl

/-- A network update preserves every open description. (The old model rewrote epoll ready lists,
so the old lemma needed the description to be no epoll. The hypothesis is kept for its shape.) -/
theorem network_file (k : KernelData) (id f) {file : OpenFileId} {opened : OpenFile}
    (held : k.openFiles.openFiles.get? file = some opened)
    (_ordinary : ∀ state, opened.target.testEpoll ≠ .is state) :
    (networkUpdate k id f).openFiles.openFiles.get? file = some opened :=
  held

/-- The socket table after one update. -/
theorem networkUpdate_socket (k : KernelData) (id other : SocketId) (f : LinuxUser.Socket → LinuxUser.Socket) :
    (networkUpdate k id f).socket? other =
      if id = other then (k.socket? other).map f else k.socket? other := by
  change (k.sockets.sockets.modify id f)[other]? = if id = other then k.sockets.sockets[other]?.map f
    else k.sockets.sockets[other]?
  rw [Std.TreeMap.getElem?_modify]
  by_cases same : id = other
  · subst other
    simp
  · rw [if_neg (fun h => same (Nat.compare_eq_eq.mp h)), if_neg same]

/-- Every socket is a VSOCK socket: the protocol state has no other alternative. -/
theorem vsock (sock : LinuxUser.Socket) : ∃ st, sock.protocolState = .vsock st := by
  cases h : sock.protocolState with
  | vsock st => exact ⟨st, rfl⟩

/-- The VSOCK state moves one network event can make: a pending connect is established or refused
(with `ECONNRESET`, lean-x86's only refusal) with its target as the peer, and a connection keeps its
peer. Every other state stays. -/
inductive VsockMove : LinuxUser.Socket.VsockState → LinuxUser.Socket.VsockState → Prop
  | stay (st) : VsockMove st st
  | established (p q) : VsockMove (.connecting p) (.connected p q)
  | refused (p) : VsockMove (.connecting p) (.failed p .ECONNRESET)
  | stream (p q q') : VsockMove (.connected p q) (.connected p q')

/-- A network event replaces at most the VSOCK state, by a `VsockMove`. -/
theorem effect_move {sock : LinuxUser.Socket} {st : LinuxUser.Socket.VsockState}
    (proto : sock.protocolState = .vsock st) (event : LinuxUser.Socket.NetworkEvent) :
    ∃ st', event.effect sock = {sock with protocolState := .vsock st'} ∧ VsockMove st st' := by
  unfold LinuxUser.Socket.NetworkEvent.effect
  simp only [proto]
  split
  · refine ⟨st, ?_, .stay st⟩
    cases sock
    simp_all
  · rename_i next eq
    refine ⟨next, rfl, ?_⟩
    cases st <;> cases event <;> (conv at eq => lhs; whnf) <;>
      (try simp only [guard, bind, Option.bind, pure, failure, Alternative.failure,
        Option.some.injEq, reduceCtorEq] at eq) <;>
      (repeat' first | contradiction | (split at eq)) <;>
      first
        | contradiction
        | (subst eq; constructor)
        | (cases eq; constructor)
        | (obtain rfl := Option.some.inj eq; constructor)
        | (simp at eq)
        | (simp at eq; subst eq; constructor)

/-- A connected socket stays connected to the same peer. -/
theorem effect_connected {sock : LinuxUser.Socket} {peer q} (proto : sock.protocolState = .vsock (.connected peer q))
    (event : LinuxUser.Socket.NetworkEvent) :
    ∃ q', (event.effect sock).protocolState = .vsock (.connected peer q') := by
  obtain ⟨st', eq, move⟩ := effect_move proto event
  rw [eq]
  cases move with
  | stay => exact ⟨q, rfl⟩
  | stream _ _ q' => exact ⟨q', rfl⟩

/-- An unconnected socket is left alone. -/
theorem effect_unconnected {sock : LinuxUser.Socket} (proto : sock.protocolState = .vsock .unconnected)
    (event : LinuxUser.Socket.NetworkEvent) : event.effect sock = sock := by
  obtain ⟨st', eq, move⟩ := effect_move proto event
  cases move
  rw [eq, ← proto]

end ProvableZdr.Gate.LinuxLemmas.Fvpl
