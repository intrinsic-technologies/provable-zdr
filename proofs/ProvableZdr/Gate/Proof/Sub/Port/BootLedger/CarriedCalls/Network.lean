import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.RowFrame
import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.LinuxLemmas.Fvpl

/-! # Boot ledger: a network decision while PID 1 carries a call

A network event changes only socket objects. PID 1's tasks, descriptors and
memory are those of the engine socket view; every VSOCK transition keeps both the connected peer
and the pending connect target (`connecting p` becomes `connected p` or `failed`), so `PeerFd`
survives (`network_peerFd`, adapted from `NetworkPeer.result_connected`). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Machine CallSetup

/-- The VSOCK state's connected peer and pending target are the heartbeat endpoint. -/
def StGood (port : Nat) : Socket.VsockState → Prop
  | .connected p _ => (p.cid.toNat, p.port.toNat) = (3, port)
  | .connecting p => (p.cid.toNat, p.port.toNat) = (3, port)
  | _ => True

def SockGood (port : Nat) (sock : Socket) : Prop := ∀ st, sock.protocolState = .vsock st → StGood port st

private def GoodAt (port : Nat) (k : KernelData) (id : SocketId) : Prop :=
  ∀ sock, k.socket? id = some sock → SockGood port sock

variable {port : Nat}

private theorem update_good {k id} (live : GoodAt port k id) (sid : SocketId) (f : Socket → Socket)
    (sameId : sid = id → ∀ s, SockGood port s → SockGood port (f s)) :
    GoodAt port (LinuxLemmas.Fvpl.networkUpdate k sid f) id := by
  intro sock found
  rw [LinuxLemmas.Fvpl.networkUpdate_socket] at found
  by_cases same : sid = id
  · simp only [same, ↓reduceIte] at found
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact sameId same old (live old was)
  · simp only [same, ↓reduceIte] at found
    exact live sock found

/-- Every VSOCK move keeps the connected peer and the pending connect target
(`LinuxLemmas.Fvpl.VsockMove`). -/
private theorem effect_good (sock : Socket) (good : SockGood port sock) (event : Socket.NetworkEvent) :
    SockGood port (event.effect sock) := by
  obtain ⟨st, proto⟩ := LinuxLemmas.Fvpl.vsock sock
  obtain ⟨st', eq, move⟩ := LinuxLemmas.Fvpl.effect_move proto event
  have g := good st proto
  intro st'' h
  rw [eq] at h
  have h' : Socket.ProtocolState.vsock st' = .vsock st'' := h
  cases h'
  cases move <;> first | exact g | trivial

private theorem result_good {k id} (live : GoodAt port k id) (sid : SocketId) (event : Socket.NetworkEvent) :
    GoodAt port (networkResult k sid event) id := by
  rw [LinuxLemmas.Fvpl.networkResult_eq]
  exact update_good live sid event.effect (fun _ s g => effect_good s g event)

/-! ## The engine socket view frames PID 1 -/

theorem view_task {s u : KernelState} (view : engineSocketView u = engineSocketView s) (t : Tid) :
    u.external.task? t = s.external.task? t :=
  congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
    (fun x : KernelState => x.external.task? t) (congrArg EngineSocketView.machine view)

theorem view_byte {s u : KernelState} (view : engineSocketView u = engineSocketView s) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a :=
  congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
    (fun x : KernelState => Control.gateByte x a) (congrArg EngineSocketView.machine view)

theorem view_nsm {s u : KernelState} (view : engineSocketView u = engineSocketView s) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
  congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
    (fun x : KernelState => x.external.drivers.nsmRequests) (congrArg EngineSocketView.machine view)

/-- A socket-target descriptor of the target state is the same at the source. -/
theorem view_socket_file {s u : KernelState} (view : engineSocketView u = engineSocketView s)
    {fd f sid} (hu : descriptorFile? u pid1 fd = some f) (t : f.target = .socket sid) :
    descriptorFile? s pid1 fd = some f := by
  have machine := congrArg EngineSocketView.machine view
  have tables (ft : FileTableId) : u.external.fileTable? ft = s.external.fileTable? ft :=
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun x : KernelState => x.external.fileTable? ft) machine
  unfold descriptorFile? at hu ⊢
  simp only [view_task view, tables] at hu
  cases ht : s.external.task? pid1 with
  | none => simp [ht] at hu
  | some task =>
    simp only [ht, Option.bind_eq_bind, Option.bind_some] at hu ⊢
    cases hf : s.external.fileTable? task.fileTable with
    | none => simp [hf] at hu
    | some tab =>
      simp only [hf, Option.bind_some] at hu ⊢
      simp only [Std.TreeMap.get?_eq_getElem?] at hu ⊢
      cases hd : tab.descriptors[fd]? with
      | none => simp [hd] at hu
      | some entry =>
        simp only [hd, Option.bind_some] at hu ⊢
        have := network_socket_file view.symm t (by simpa [Std.TreeMap.get?_eq_getElem?] using hu)
        simpa [Std.TreeMap.get?_eq_getElem?] using this

theorem view_sockId {s u : KernelState} (view : engineSocketView u = engineSocketView s) (fd : Nat) :
    (descriptorFile? u pid1 fd).bind installed.vsock.socketId =
      (descriptorFile? s pid1 fd).bind installed.vsock.socketId := by
  have sid_of {f : OpenFile} {i : Nat} (h : installed.vsock.socketId f = some i) :
      f.target = .socket i := by
    change (match f.target with | .socket j => some j | _ => none) = some i at h
    cases t : f.target <;> simp_all
  cases hu : descriptorFile? u pid1 fd <;> cases hs : descriptorFile? s pid1 fd
  · rfl
  · rename_i g
    cases hg : installed.vsock.socketId g
    · simp [hg]
    · have back := view_socket_file view.symm hs (sid_of hg)
      rw [hu] at back; cases back
  · rename_i f
    cases hf : installed.vsock.socketId f
    · simp [hf]
    · have back := view_socket_file view hu (sid_of hf)
      rw [hs] at back; cases back
  · rename_i f g
    cases hf : installed.vsock.socketId f
    · cases hg : installed.vsock.socketId g
      · simp [hf, hg]
      · have back := view_socket_file view.symm hs (sid_of hg)
        rw [hu] at back; cases back; simp_all
    · have back := view_socket_file view hu (sid_of hf)
      rw [hs] at back; cases back; simp [hf]

/-- Network input preserves both the socket descriptor and its established peer. -/
theorem network_livePeerFd {s u id event es fd port} (step : Engine.step P s (.network id event) = .next u es)
    (old : LivePeerFd s fd port) : LivePeerFd u fd port := by
  obtain ⟨file,sid,opened,target,peer⟩ := old
  exact ⟨file,sid,view_socket_file (network_view step).symm opened target,target,network_peer step target peer⟩

/-- `PeerFd` survives every network decision. -/
theorem network_peerFd {s u id event es} (vs : OnlyVsockSockets s.external) (step : Engine.step P s (.network id event) = .next u es)
    {fd : Nat} (old : PeerFd s fd port) : PeerFd u fd port := by
  have view := network_view step
  obtain ⟨sock, lookup, enabled⟩ := network_enabled_of_step step
  obtain ⟨after, _⟩ := network_step lookup enabled step
  -- the socket of a socket-target descriptor is good at the target
  have good : ∀ f sid, descriptorFile? u pid1 fd = some f → f.target = .socket sid →
      GoodAt port u.external sid := by
    intro f sid hu t
    have hs := view_socket_file view hu t
    have src : GoodAt port s.external sid := by
      intro so found st proto
      cases st with
      | connected p q =>
        have := old.1 f hs (p.cid.toNat, p.port.toNat) (by
          simp [vsock_peer_eq, t, KernelData.socketForTarget?, found, Socket.vsockState?, proto,
            bind, Option.bind, pure])
        exact this
      | connecting p =>
        exact old.2 f hs so p (by simp [t, KernelData.socketForTarget?, found])
          (by simp [Socket.vsockState?, proto])
      | _ => trivial
    rw [after]
    exact result_good src id event
  refine ⟨fun f hu p hp => ?_, fun f hu so p hso hst => ?_⟩
  · cases t : f.target with
    | socket sid =>
      rw [vsock_peer_eq, t] at hp
      change (do
        let a ← u.external.socket? sid
        let .connected remote _ ← a.vsockState? | none
        return (remote.cid.toNat, remote.port.toNat)) = some p at hp
      cases hs : u.external.socket? sid with
      | none => simp [hs] at hp
      | some so =>
        cases proto : so.protocolState with
        | vsock st =>
          have g := good f sid hu t so hs st proto
          cases st <;> simp [hs, Socket.vsockState?, proto, bind, Option.bind, pure] at hp
          rw [← hp]; exact g
    | _ => simp [vsock_peer_eq, t, KernelData.socketForTarget?, bind, Option.bind] at hp
  · cases t : f.target with
    | socket sid =>
      rw [t] at hso
      cases proto : so.protocolState with
      | vsock st =>
        have g := good f sid hu t so hso st proto
        simp [Socket.vsockState?, proto] at hst
        subst hst
        exact g
    | _ => rw [t] at hso; simp [KernelData.socketForTarget?] at hso

end ProvableZdr.Gate.Proof.Boot
