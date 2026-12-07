import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Decisions

/-! # Boot ledger: transporting socket-wrapper rows

`RowFrame h s h' u`: every stage that holds at `h` holds at `h'`, the socket of each PID-1 descriptor and the
socket objects are the same at `s` and `u`, and so is every byte of PID 1's space. Every
socket-group wrapper row then transports from `(h, s)` to `(h', u)` (`wrapperRow_transport`). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup

structure RowFrame (h : List Edge) (s : KernelState) (h' : List Edge) (u : KernelState) : Prop where
  stage : ∀ st : Stage, st.Holds h → st.Holds h'
  fd : ∀ fd, (descriptorFile? u pid1 fd).bind installed.vsock.socketId =
    (descriptorFile? s pid1 fd).bind installed.vsock.socketId
  peer : ∀ fd, PeerFd s fd → PeerFd u fd
  byte : ∀ a, Control.gateByte u a = Control.gateByte s a
  livePeer : ∀ fd port, LivePeerFd s fd port → LivePeerFd u fd port
  fresh : ∀ id, FreshSocket s.external id → FreshSocket u.external id
  sessionTarget : ∀ fd, PeerFd s fd 5000 → PeerFd u fd 5000

namespace RowFrame
variable {h h' : List Edge} {s u : KernelState} (fr : RowFrame h s h' u)
include fr

theorem sockFd {fd id : Nat} (old : SockFd s fd id) : SockFd u fd id := by
  unfold SockFd at *; rw [fr.fd]; exact old

theorem heartbeat {st : Nat → Stage} {fd : Nat} (old : HeartbeatAt st h s fd) :
    HeartbeatAt st h' u fd := by
  obtain ⟨id, holds, sock, peer⟩ := old
  exact ⟨id, fr.stage _ holds, fr.sockFd sock, (st id).heartbeatPeer_transport (fr.peer _) (fr.livePeer _ _) peer⟩

theorem sockaddr {a port n : Nat} (old : SockaddrPart s a port n) : SockaddrPart u a port n :=
  fun j lt => (fr.byte _).trans (old j lt)

end RowFrame

/-- Every socket-group wrapper row transports along a row frame. -/
theorem wrapperRow_transport {chain mode h s h' u ctx} (c : chain ∈ socketChains)
    (fr : RowFrame h s h' u) (r : wrapperRow chain mode h s ctx) : wrapperRow chain mode h' u ctx := by
  simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false] at c
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨cc, lo, hi, rbp, pre, post⟩ := r
    exact ⟨cc, lo, hi, rbp, fun p => (pre p).imp_left (fr.stage _),
      fun p m => (post p m).imp fun id ⟨a, b, new⟩ => ⟨fr.stage _ a, fr.sockFd b, fr.fresh id new⟩⟩
  · obtain ⟨cc, lo, hi, rbp, pre, post⟩ := r
    exact ⟨cc, lo, hi, rbp, fun p => (pre p).imp_left (fr.stage _),
      fun p m => (post p m).imp fun id ⟨a, b, new⟩ => ⟨fr.stage _ a, fr.sockFd b, fr.fresh id new⟩⟩
  all_goals first
    | (obtain ⟨cc, lo, hi, rbp, id, sock, pre, post⟩ := r
       refine ⟨cc, lo, hi, rbp, id, fr.sockFd sock, fun p => ?_, fun p m => ?_⟩
       · obtain ⟨rdi, addr, rdx, nr, alt⟩ := pre p
         refine ⟨rdi, fun b => fr.sockaddr (addr b), rdx, nr, ?_⟩
         rcases alt with ⟨a, mode, new⟩ | ⟨call, a, peer, session⟩
         · exact .inl ⟨fr.stage _ a, mode, fr.fresh _ new⟩
         · exact .inr ⟨call, fr.stage _ a, fun sc => fr.peer _ (peer sc), fun sc => fr.sessionTarget _ (session sc)⟩
       · obtain ⟨a, peer⟩ := post p m
         exact ⟨fr.stage _ a, peer.transport (fr.peer _) (fr.livePeer _)⟩)
    | (obtain ⟨lo, hi, pre, post⟩ := r
       refine ⟨lo, hi, fun p => ?_, fun p => ?_⟩
       · obtain ⟨a, b, c, d, alt⟩ := pre p
         exact ⟨a, b, c, d, fr.heartbeat alt⟩
       · obtain ⟨x, y⟩ := post p
         exact ⟨fun q => fr.heartbeat (x q), fun q => fr.heartbeat (y q)⟩)
    | (obtain ⟨lo, hi, r14, pre, post⟩ := r
       refine ⟨lo, hi, r14, fun p => ?_, fun p => ?_⟩
       · obtain ⟨a, b, c, d, x⟩ := pre p
         exact ⟨a, b, c, d, fr.heartbeat x⟩
       · obtain ⟨x, y⟩ := post p
         refine ⟨fun q => fr.heartbeat (x q), fun q => ?_⟩
         obtain ⟨b, hb, byte, bss⟩ := y q
         exact ⟨b, fr.heartbeat hb, (fr.byte _).trans byte, bss⟩)
    | (obtain ⟨lo, hi, pre, post⟩ := r
       refine ⟨lo, hi, fun p => ?_, fun p m => fr.stage _ (post p m)⟩
       obtain ⟨a, b, x⟩ := pre p
       exact ⟨a, b, fr.heartbeat x⟩)

end ProvableZdr.Gate.Proof.Boot
