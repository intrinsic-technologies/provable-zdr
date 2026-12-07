import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.LinuxLemmas.Fvpl

/-! # Boot ledger: a network decision frames PID 1's descriptors and peers

A copy of `CarriedCalls/Network.lean` (same proofs, namespace `K1`): `Frame.lean` cannot import
that module, which imports `Frame.lean`. A network event changes only socket objects; every
VSOCK transition keeps both the connected peer and the pending connect target, so `PeerFd`
survives (`network_peerFd`). Added here: `view_marker` (a file descriptor of the target is the
source's). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Machine CallSetup

namespace K1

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

/-- A non-epoll description of the target is the source's. -/
theorem view_file_back {s u : KernelState} (view : engineSocketView u = engineSocketView s) {ofd}
    {file : OpenFile} (found : u.external.openFiles.openFiles.get? ofd = some file)
    (kind : ∀ e, file.target ≠ .epoll e) :
    s.external.openFiles.openFiles.get? ofd = some file := by
  have project := congrArg (fun v : EngineSocketView => v.file ofd) view
  let mask := fun (f : OpenFile) => match f.target.testEpoll with
    | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
  change (u.external.openFiles.openFiles.get? ofd).map mask =
    (s.external.openFiles.openFiles.get? ofd).map mask at project
  have unchanged : mask file = file := by
    cases t : file.target <;> simp_all [mask, OpenTarget.testEpoll]
  rw [found, Option.map_some, unchanged] at project
  cases sf : s.external.openFiles.openFiles.get? ofd with
  | none => rw [sf] at project; contradiction
  | some actual =>
    rw [sf] at project
    have equal : file = mask actual := Option.some.inj project
    have k := congrArg OpenFile.target equal
    cases t : actual.target <;> simp [mask, t, OpenTarget.testEpoll] at k equal ⊢
    all_goals first | exact equal.symm | exact (kind _ k).elim

/-- `MarkerOnly` across an engine-socket-view frame. -/
theorem view_marker {s u : KernelState} (view : engineSocketView u = engineSocketView s)
    (old : MarkerOnly s) : MarkerOnly u := by
  intro n f hu
  have tables (ft : FileTableId) : u.external.fileTable? ft = s.external.fileTable? ft :=
    congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
      (fun x : KernelState => x.external.fileTable? ft) (congrArg EngineSocketView.machine view)
  by_cases ep : ∃ e, f.target = .epoll e
  · exfalso
    obtain ⟨e, fe⟩ := ep
    -- the source has a description at the same id whose mask is an epoll; MarkerOnly says file 6
    unfold descriptorFile? at hu
    simp only [view_task view, tables, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨task, ht, tab, hf, entry, hd, ho⟩ := hu
    have project := congrArg (fun v : EngineSocketView => v.file entry.openFileId) view
    let mask := fun (f : OpenFile) => match f.target.testEpoll with
      | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
    change (u.external.openFiles.openFiles.get? entry.openFileId).map mask =
      (s.external.openFiles.openFiles.get? entry.openFileId).map mask at project
    rw [ho] at project
    cases sf : s.external.openFiles.openFiles.get? entry.openFileId with
    | none => rw [sf] at project; contradiction
    | some actual =>
      have src : descriptorFile? s pid1 n = some actual := by
        simp only [descriptorFile?, ht, hf, hd, sf, Option.bind_eq_bind, Option.bind_some]
      have six := old n actual src
      rw [sf] at project
      have k := congrArg OpenFile.target (Option.some.inj project)
      simp [mask, fe, six, OpenTarget.testEpoll] at k
  · have kind : ∀ e, f.target ≠ .epoll e := fun e h => ep ⟨e, h⟩
    unfold descriptorFile? at hu
    simp only [view_task view, tables, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨task, ht, tab, hf, entry, hd, ho⟩ := hu
    have back := view_file_back view ho kind
    exact old n f (by simp only [descriptorFile?, ht, hf, hd, back, Option.bind_eq_bind, Option.bind_some])

end K1
end ProvableZdr.Gate.Proof.Boot
