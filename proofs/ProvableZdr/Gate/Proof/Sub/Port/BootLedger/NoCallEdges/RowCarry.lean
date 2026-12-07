import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs

/-! # Boot ledger: carrying a boot row to a new endpoint

A boot row reads the history only through `callers` and `Stage.Holds`, and the state only through
PID 1's descriptors (`MarkerOnly`, `SockFd`, `PeerFd`) and PID-1 bytes (`Control.gateByte`), all in
positive positions. So a row at the same context and mode carries to any new history and state
that keep those. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

namespace K1

/-- What a row needs of the new history `h'` and state `u`. -/
structure Carry (h h' : List Edge) (s u : KernelState) : Prop where
  calls : callers h' = callers h
  hold : ∀ st : Stage, st.Holds h → st.Holds h'
  marker : MarkerOnly s → MarkerOnly u
  sock : ∀ fd id, SockFd s fd id → SockFd u fd id
  peer : ∀ fd, PeerFd s fd → PeerFd u fd
  bytes : ∀ a, Control.gateByte u a = Control.gateByte s a
  livePeer : ∀ fd port, LivePeerFd s fd port → LivePeerFd u fd port
  fresh : ∀ id, FreshSocket s.external id → FreshSocket u.external id
  sessionTarget : ∀ fd, PeerFd s fd 5000 → PeerFd u fd 5000

theorem ite_mono {c : Prop} [Decidable c] {A A' B B' : Prop} (ha : A → A') (hb : B → B') :
    (if c then A else B) → (if c then A' else B') := by
  split
  · exact ha
  · exact hb

theorem imp_mono {P A A' : Prop} (m : A → A') : (P → A) → (P → A') := fun f p => m (f p)

section
variable {h h' : List Edge} {s u : KernelState} (c : Carry h h' s u)
include c

theorem Carry.sockaddr {a port n} : SockaddrPart s a port n → SockaddrPart u a port n :=
  fun old j lt => (c.bytes _).trans (old j lt)

theorem Carry.sessionAt {fd} : SessionAt h s fd → SessionAt h' u fd :=
  SessionAt.transport (fun id => c.hold (.sessionConnected id)) (c.sock fd) (c.livePeer fd 5000)

theorem Carry.connectPeer {second fd} : ConnectPeer second s fd → ConnectPeer second u fd :=
  ConnectPeer.transport (c.peer fd) (c.livePeer fd)

theorem Carry.byte {a b} : Control.gateByte s a = some b → Control.gateByte u a = some b :=
  fun old => (c.bytes a).trans old

theorem Carry.heartbeat {st fd} : HeartbeatAt st h s fd → HeartbeatAt st h' u fd :=
  fun ⟨id, hold, sock, peer⟩ => ⟨id, c.hold _ hold, c.sock _ _ sock,
    (st id).heartbeatPeer_transport (c.peer _) (c.livePeer _ _) peer⟩

end

attribute [local irreducible] Stage.Holds MarkerOnly SockFd FreshSocket PeerFd SessionAt ConnectPeer SockaddrPart HeartbeatAt
  Control.gateByte

/-- Monotonicity through the row connectives, closing leaves with the carry `c`. -/
macro "row_mono " c:term : tactic => `(tactic| repeat' (first
  | with_reducible refine ite_mono ?_ ?_
  | with_reducible refine And.imp ?_ ?_
  | with_reducible refine Or.imp ?_ ?_
  | with_reducible refine Exists.imp fun _ => ?_
  | with_reducible refine imp_mono ?_
  | exact fun x => x
  | with_reducible exact ($c).hold _
  | with_reducible exact ($c).fresh _
  | with_reducible exact ($c).marker
  | with_reducible exact ($c).sock _ _
  | with_reducible exact ($c).peer _
  | with_reducible exact ($c).sessionAt
  | with_reducible exact ($c).connectPeer
  | with_reducible exact ($c).sessionTarget _
  | with_reducible exact ($c).sockaddr
  | with_reducible exact ($c).byte
  | with_reducible exact ($c).heartbeat))

variable {h h' : List Edge} {s u : KernelState}

theorem entryRow_carry (c : Carry h h' s u) {ctx} : entryRow h s ctx → entryRow h' u ctx := by
  unfold entryRow; dsimp only; row_mono c

theorem mainRow_carry (c : Carry h h' s u) {ctx} : mainRow h s ctx → mainRow h' u ctx := by
  unfold mainRow; dsimp only; row_mono c

theorem connectRow_carry (c : Carry h h' s u) {second ctx} :
    connectRow second h s ctx → connectRow second h' u ctx := by
  unfold connectRow; dsimp only; row_mono c

theorem heartbeatRow_carry (c : Carry h h' s u) {ctx} :
    heartbeatRow h s ctx → heartbeatRow h' u ctx := by
  unfold heartbeatRow; dsimp only; row_mono c

theorem wrapperRow_carry (c : Carry h h' s u) {chain mode ctx} :
    wrapperRow chain mode h s ctx → wrapperRow chain mode h' u ctx := by
  unfold wrapperRow; dsimp only
  split <;> row_mono c

theorem bootRow_carry (c : Carry h h' s u) {mode ctx} :
    bootRow h s mode ctx → bootRow h' u mode ctx := by
  unfold bootRow
  rw [c.calls]
  split
  · exact entryRow_carry c
  · exact mainRow_carry c
  · exact connectRow_carry c
  · exact connectRow_carry c
  · exact heartbeatRow_carry c
  · exact wrapperRow_carry c

end K1
end ProvableZdr.Gate.Proof.Boot
