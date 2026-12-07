import ProvableZdr.Gate.Contracts.Boot.EmissionMonitor
import ProvableZdr.Gate.Contracts.Boot.EmissionSources
import ProvableZdr.Gate.Contracts.Boot.Socket

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private abbrev sockets (h : List Edge) := socketHistory installed (history h)
private abbrev channel (h : List Edge) := channels (vsockOut installed.vsock (history h))
private abbrev output (e : Edge) := e.events.filterMap installed.vsock.output

/-- The observable socket transitions before the first framed read. A receipt
records the actual peer byte. Its value is checked only on the later close. -/
inductive SocketAction (h : List Edge) (e : Edge) (c : Call) : Prop where
  | send (id : Nat) (f : OpenFile) (write : c.nr = 1) (file : e.callFile c = some f)
      (target : f.target = .socket id) (peer : installed.vsock.peer e.before f = some (3,9000))
      (packet : output e = [.stream id (octets [0xb7])])
      (route : (channel h).active.lookup id = some 9000) (fresh : (channel h).heartbeat = .empty)
      (first : (sockets h).creations = 1) (connected : (sockets h).connected = true)
      (live : (sockets h).live = some id) (unsent : (sockets h).heartbeatWritten = .empty)
  | receive (id : Nat) (f : OpenFile) (byte : UInt8) (read : c.nr = 0)
      (file : e.callFile c = some f) (target : f.target = .socket id)
      (peer : installed.vsock.peer e.before f = some (3,9000)) (result : c.result = some 1)
      (out : output e = []) (first : (sockets h).creations = 1)
      (connected : (sockets h).connected = true) (live : (sockets h).live = some id)
      (sent : (sockets h).heartbeatWritten = octets [0xb7])
      (bytes : returnedBytes e c c.args.arg2 = some (octets [byte]))
  | close (id : Nat) (close : c.nr = 3) (out : output e = [.close id])
      (route : (channel h).active.lookup id = some 9000)
      (first : (sockets h).creations = 1) (live : (sockets h).live = some id)
      (sent : (sockets h).heartbeatWritten = octets [0xb7]) (echo : (sockets h).echo = octets [0xb7])
  | acquire (fd id : Nat) (sock : c.nr = 41) (family : c.args.arg1 = 40)
      (kind : c.args.arg2 = 0x80001) (protocol : c.args.arg3 = 0) (result : c.result = some (.ofNat fd))
      (installedFd : (descriptorFile? e.after pid1 fd).bind installed.vsock.socketId = some id)
      (out : output e = []) (free : (sockets h).live = none)
      (permitted : (sockets h).creations = 0 ∨ (sockets h).creations = 1 ∧ (sockets h).heartbeatClosed = true)
      (capacity : (h.filter fun e => e.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)).length < 2)
  | connect (second : Bool) (id : Nat) (connect : c.nr = 42)
      (out : output e = [.connect id 3 (if second then 5000 else 9000) false])
      (fresh : (channel h).active.lookup id = none) (prior : (channel h).connects = if second then [9000] else [])
      (sent : second = true → (channel h).heartbeat = octets [0xb7])
      (created : (sockets h).creations = if second then 2 else 1)
      (live : (sockets h).live = some id) (unconnected : (sockets h).connected = false)

private theorem socket_id {f : OpenFile} {id : Nat} (target : f.target = .socket id) :
    installed.vsock.socketId f = some id := by
  change (match f.target with | .socket sock => some sock | _ => none) = _
  rw [target]

private theorem control_raw {h : List Edge} {e : Edge} (out : output e = [] ∨ ∃ id, output e = [.close id]) :
    rawAt installed (h ++ [e]) = rawAt installed h := by
  rcases out with empty | ⟨id,closed⟩
  · have ops : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
      simp [vsockOut,show e.events.filterMap installed.vsock.output = [] from empty]
    exact congrArg (fun xs => (channels xs).session) ops
  · have ops : vsockOut installed.vsock (history (h ++ [e])) =
        vsockOut installed.vsock (history h) ++ [(e.actor,.close id)] := by
      simp [vsockOut,show e.events.filterMap installed.vsock.output = [.close id] from closed]
    unfold rawAt
    rw [ops]
    simp only [channels,List.foldl_append,List.foldl_cons,List.foldl_nil]
    split <;> rfl

/-- Channel, parser and monitor effects of each measured boot transition. -/
theorem SocketAction.observe {h : List Edge} {e : Edge} {c : Call}
    (action : SocketAction h e c) (old : ChannelFacts installed h) (call : e.call = some c)
    (pid : c.tid = pid1) (actor : e.actor = some pid1)
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (phase : (monAt installed h).session.phase = .attest) (idle : (monAt installed h).active = none)
    (liveMon : (monAt installed h).terminalKill = false) :
    ChannelFacts installed (h ++ [e]) ∧ rawAt installed (h ++ [e]) = rawAt installed h ∧
    SameSources (rxAt installed h) (rxAt installed (h ++ [e])) ∧
    Spec.Gate.observe installed (monAt installed h) e = monAt installed h ∧ c.nr ≠ 228 := by
  have silent := nsm_silent log
  cases action with
  | send id f nr file target peer packet route fresh first connected live unsent =>
    obtain ⟨ch,raw,_⟩ := heartbeat_send old call nr actor packet route fresh first connected live unsent
    exact ⟨ch,raw,(boot_send_open_sources call (.inl nr) log).1,
      heartbeat_monitor _ call pid (.inr nr) file target peer (socket_id target) phase idle liveMon silent
        (.inr ⟨_,packet⟩),by omega⟩
  | receive id f byte nr file target peer result out first connected live sent bytes =>
    have fd : (e.callFile c).bind installed.vsock.socketId = (sockets h).live := by
      rw [file,Option.bind_some,socket_id target,live]
    exact ⟨(heartbeat_receive old call nr pid result out first connected fd sent bytes).1,
      control_raw (.inl out),boot_read_sources call nr pid file (.inr peer) log,
      heartbeat_monitor _ call pid (.inl nr) file target peer (socket_id target) phase idle liveMon silent
        (.inl out),by omega⟩
  | close id nr out route first live sent echo =>
    exact ⟨(heartbeat_close old call nr actor out route first live sent echo).1,
      control_raw (.inr ⟨_,out⟩),socket_control_sources call (.inr (.inr nr)) log,
      socket_control_monitor call pid (.inr (.inr nr)) phase idle silent (.inr (.inr ⟨_,out⟩)),by omega⟩
  | acquire fd id nr family kind protocol result installedFd out free permitted capacity =>
    exact ⟨(socket_acquired old call nr pid family kind protocol result installedFd out free permitted capacity).1,
      control_raw (.inl out),socket_control_sources call (.inl nr) log,
      socket_control_monitor call pid (.inl nr) phase idle silent (.inl out),by omega⟩
  | connect second id nr out fresh prior sent created live unconnected =>
    obtain ⟨ch,_,raw⟩ := boot_connect second old call nr actor out fresh prior sent created live unconnected
    exact ⟨ch,raw,socket_control_sources call (.inr (.inl nr)) log,
      socket_control_monitor call pid (.inr (.inl nr)) phase idle silent (.inr (.inl ⟨_,_,out⟩)),by omega⟩

end ProvableZdr.Gate.Proof.Boot
