import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.Socket

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

private def Connected (sock : Socket) (peer : Socket.VsockAddress) : Prop :=
  ∃ q, sock.protocolState = .vsock (.connected peer q)

private theorem sock_modify (k : KernelData) (id other : SocketId) (f : Socket → Socket) :
    (k.modifySocket id f).socket? other = if id = other then (k.socket? other).map f else k.socket? other := by
  by_cases same : id = other
  · subst other
    simp [KernelData.modifySocket, KernelData.socket?, SocketTable.modify, SocketTable.socket?]
  · have diff : compare id other ≠ .eq := by simpa using same
    simp [KernelData.modifySocket, KernelData.socket?, SocketTable.modify, SocketTable.socket?,
      Std.TreeMap.getElem?_modify, same, diff]

private def ConnectedAt (k : KernelData) (id : SocketId) (peer : Socket.VsockAddress) : Prop :=
  ∃ sock, k.socket? id = some sock ∧ Connected sock peer

private theorem update_connected {k id peer} (live : ConnectedAt k id peer)
    (sid : SocketId) (f : Socket → Socket) (sameId : sid = id → ∀ s, Connected s peer → Connected (f s) peer) :
    ConnectedAt (LinuxLemmas.Fvpl.networkUpdate k sid f) id peer := by
  obtain ⟨old, found, proto⟩ := live
  by_cases same : sid = id
  · exact ⟨f old, by simp [LinuxLemmas.Fvpl.networkUpdate_socket, same, found], sameId same old proto⟩
  · exact ⟨old, by simp [LinuxLemmas.Fvpl.networkUpdate_socket, same, found], proto⟩

-- Every connected-state arm of the VSOCK transition keeps its peer, including full and half
-- shutdown. Unaccepted inputs leave the socket alone.
private theorem effect_connected (sock : Socket) (peer : Socket.VsockAddress)
    (live : Connected sock peer) (event : Socket.NetworkEvent) :
    Connected (event.effect sock) peer := by
  obtain ⟨q, proto⟩ := live
  exact LinuxLemmas.Fvpl.effect_connected proto event

private theorem result_connected {k id peer} (live : ConnectedAt k id peer)
    (sid : SocketId) (event : Socket.NetworkEvent) :
    ConnectedAt (networkResult k sid event) id peer := by
  rw [LinuxLemmas.Fvpl.networkResult_eq]
  exact update_connected live sid event.effect (fun _ s c => effect_connected s peer c event)

/-- The frozen wire observer still sees the same remote CID and port after a
peer decision. -/
theorem network_peer {s u id event es} {file : OpenFile} {sid peer}
    (step : Engine.step P s (.network id event) = .next u es)
    (target : file.target = .socket sid)
    (seen : installed.vsock.peer s file = some peer) : installed.vsock.peer u file = some peer := by
  obtain ⟨sock, lookup, enabled⟩ := network_enabled_of_step step
  obtain ⟨after, _⟩ := network_step lookup enabled step
  have form (x : KernelState) : installed.vsock.peer x file = (do
      let a ← x.external.socket? sid
      let .connected remote _ ← a.vsockState? | none
      return (remote.cid.toNat,remote.port.toNat)) := by
    change (do
      let .socket id := file.target | none
      let a ← x.external.socket? id
      let .connected remote _ ← a.vsockState? | none
      return (remote.cid.toNat,remote.port.toNat)) = _
    rw [target]
  rw [form] at seen ⊢
  cases lookupSid : s.external.socket? sid with
  | none => simp [lookupSid] at seen
  | some src =>
    cases prot : src.protocolState with
    | vsock q =>
      cases q with
      | connected remote stream =>
        obtain ⟨last, found, q', same⟩ := result_connected ⟨src,lookupSid,stream,prot⟩ id event
        simp [lookupSid, Socket.vsockState?, prot] at seen
        rw [after]
        simpa [found, Socket.vsockState?, same] using seen
      | _ => simp [lookupSid, Socket.vsockState?, prot] at seen

theorem network_socket_file {s u : KernelState} {ofd sid} {file : OpenFile}
    (view : engineSocketView u = engineSocketView s) (target : file.target = .socket sid)
    (found : s.external.openFiles.openFiles.get? ofd = some file) :
    u.external.openFiles.openFiles.get? ofd = some file := by
  have project := congrArg (fun v : EngineSocketView => v.file ofd) view
  let mask := fun (f : OpenFile) => match f.target.testEpoll with
    | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
  change (u.external.openFiles.openFiles.get? ofd).map mask =
    (s.external.openFiles.openFiles.get? ofd).map mask at project
  have unchanged : mask file = file := by simp [mask, target, OpenTarget.testEpoll]
  rw [found, Option.map_some, unchanged] at project
  cases uf : u.external.openFiles.openFiles.get? ofd with
  | none => rw [uf] at project; contradiction
  | some actual =>
    rw [uf] at project
    have equal : mask actual = file := Option.some.inj project
    have kind := congrArg OpenFile.target equal
    rw [target] at kind
    cases t : actual.target <;> simp [mask, t, OpenTarget.testEpoll] at kind equal ⊢ <;> assumption

theorem SessionFd.live_network {s u id event es ch} (live : SessionFd.live ch installed s)
    (step : Engine.step P s (.network id event) = .next u es) : SessionFd.live ch installed u := by
  obtain ⟨desc, file, found, sock, peer⟩ := live
  have view := network_view step
  have descriptor : descriptorId u pid1 ch.fd = descriptorId s pid1 ch.fd := by
    have machine := congrArg EngineSocketView.machine view
    have tasks : u.external.task? pid1 = s.external.task? pid1 :=
      congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
        (fun x : KernelState => x.external.task? pid1) machine
    have tables (ft : FileTableId) : u.external.fileTable? ft = s.external.fileTable? ft :=
      congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
        (fun x : KernelState => x.external.fileTable? ft) machine
    unfold descriptorId
    simp only [tasks, tables]
  have target : file.target = .socket ch.socket := by
    change (match file.target with | .socket i => some i | _ => none) = some ch.socket at sock
    cases t : file.target <;> simp_all
  refine ⟨descriptor.trans desc, file, ?_, sock, network_peer step target peer⟩
  exact network_socket_file view target found

theorem network_noKvm {s u} (old : LinuxUserProofs.VM.NoKvm s.external)
    (view : engineSocketView u = engineSocketView s) : LinuxUserProofs.VM.NoKvm u.external := by
  constructor
  · intro id file found obj target
    let mask := fun (f : OpenFile) => match f.target.testEpoll with
      | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
    have eq := congrArg (fun v : EngineSocketView => v.file id) view
    change (u.external.openFiles.openFiles.get? id).map mask = (s.external.openFiles.openFiles.get? id).map mask at eq
    rw [found] at eq
    cases src : s.external.openFiles.openFiles.get? id with
    | none => rw [src] at eq; contradiction
    | some f =>
      rw [src] at eq
      have sameTarget :=  congrArg OpenFile.target (Option.some.inj eq)
      have h : (mask file).target = .driver (.kvm obj) := by simp [mask, target, OpenTarget.testEpoll]
      rw [h] at sameTarget
      apply old.files id f src obj
      cases kind : f.target <;> simp_all [mask, OpenTarget.testEpoll]
  · have frame := congrArg EngineSocketView.machine view
    have same : u.external.drivers.kvm = s.external.drivers.kvm :=
      congrArg (a₁ := (engineSocketView u).machine) (a₂ := (engineSocketView s).machine)
        (fun x : KernelState => x.external.drivers.kvm) frame
    exact same ▸ old.vms

def VsockProtocol (sock : Socket) : Prop := ∃ st, sock.protocolState = .vsock st
def OnlyVsockSockets (k : KernelData) : Prop := ∀ id sock, k.socket? id = some sock → VsockProtocol sock

private theorem modify_protocols {k : KernelData} (protocols : OnlyVsockSockets k)
    (id : SocketId) (f : Socket → Socket) (keep : ∀ sock, VsockProtocol sock → VsockProtocol (f sock)) :
    OnlyVsockSockets (k.modifySocket id f) := by
  intro other sock found
  rw [sock_modify] at found
  by_cases equal : id = other
  · simp only [equal, ↓reduceIte] at found
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact keep old (protocols other old was)
  · simp only [equal, ↓reduceIte] at found
    exact protocols other sock found

/-- On lean-x86 every socket is a VSOCK socket (`LinuxLemmas.Fvpl.vsock`). -/
theorem network_protocols {s u id event es} (_protocols : OnlyVsockSockets s.external)
    (_step : Engine.step P s (.network id event) = .next u es) : OnlyVsockSockets u.external :=
  fun _ sock _ => LinuxLemmas.Fvpl.vsock sock

end ProvableZdr.Gate.Proof
