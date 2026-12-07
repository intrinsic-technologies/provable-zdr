import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

/-- A PID-1 send on the first connection appends the measured byte to the
heartbeat. A blocked send can emit this packet before returning. -/
theorem heartbeat_send {h : List Edge} {e : Edge} {c : Call} {id : Nat}
    (old : ChannelFacts installed h) (call : e.call = some c) (write : c.nr = 1)
    (actor : e.actor = some pid1)
    (packet : e.events.filterMap installed.vsock.output = [.stream id (octets [0xb7])])
    (route : (channels (vsockOut installed.vsock (history h))).active.lookup id = some 9000)
    (fresh : (channels (vsockOut installed.vsock (history h))).heartbeat = .empty)
    (first : (socketHistory installed (history h)).creations = 1)
    (connected : (socketHistory installed (history h)).connected = true)
    (live : (socketHistory installed (history h)).live = some id)
    (unsent : (socketHistory installed (history h)).heartbeatWritten = .empty) :
    ChannelFacts installed (h ++ [e]) ∧
      rawAt installed (h ++ [e]) = rawAt installed h ∧
      (socketHistory installed (history (h ++ [e]))).heartbeatWritten = octets [0xb7] := by
  let ch := channels (vsockOut installed.vsock (history h))
  have ops : vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) ++ [(some pid1, .stream id (octets [0xb7]))] := by
    simp [vsockOut, packet, actor]
  have next : channels (vsockOut installed.vsock (history (h ++ [e]))) =
      {ch with heartbeat := octets [0xb7]} := by
    rw [ops]
    unfold channels
    rw [List.foldl_append]
    change (match ch.active.lookup id with
      | some 9000 => {ch with heartbeat := ch.heartbeat ++ octets [0xb7]}
      | some 5000 => {ch with session := ch.session ++ octets [0xb7]}
      | _ => {ch with valid := false}) = _
    change ch.active.lookup id = some 9000 at route
    change ch.heartbeat = .empty at fresh
    rw [route, fresh]
    rfl
  have hist : (socketHistory installed (history (h ++ [e]))).valid = true ∧
      (socketHistory installed (history (h ++ [e]))).heartbeatWritten = octets [0xb7] := by
    have valid := old.sockets
    unfold socketHistory at *
    simp only [history, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    generalize List.foldl _ _ h = past at first connected live unsent valid ⊢
    simp [call, write, packet, actor, connected, live, first, unsent, valid, Id.run, bind, pure, forIn]
    <;> rfl
  have session := congrArg Channels.session next
  refine ⟨⟨?_, hist.1, ?_, ?_, ?_, ?_⟩, session, hist.2⟩
  · simpa [List.filter_append, call, write] using old.count
  · rw [next]; exact old.channel
  · rw [next]; exact old.connects
  · rw [next]; exact (by decide +kernel : (octets [0xb7]).toList <+: [0xb7])
  · rw [next]; exact fun _ => rfl

/-- A completed heartbeat read records whatever single byte the peer
supplied. Equality to 0xb7 is tested by the gate before the close. -/
theorem heartbeat_receive {h : List Edge} {e : Edge} {c : Call} {byte : UInt8}
    (old : ChannelFacts installed h) (call : e.call = some c) (read : c.nr = 0)
    (parent : c.tid = pid1) (result : c.result = some 1)
    (silent : e.events.filterMap installed.vsock.output = [])
    (first : (socketHistory installed (history h)).creations = 1)
    (connected : (socketHistory installed (history h)).connected = true)
    (fd : (e.callFile c).bind installed.vsock.socketId = (socketHistory installed (history h)).live)
    (sent : (socketHistory installed (history h)).heartbeatWritten = octets [0xb7])
    (bytes : returnedBytes e c c.args.arg2 = some (octets [byte])) :
    ChannelFacts installed (h ++ [e]) ∧
      (socketHistory installed (history (h ++ [e]))).echo =
        (socketHistory installed (history h)).echo ++ octets [byte] := by
  have ops : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut, silent]
  have hist : (socketHistory installed (history (h ++ [e]))).valid = true ∧
      (socketHistory installed (history (h ++ [e]))).echo =
        (socketHistory installed (history h)).echo ++ octets [byte] := by
    have valid := old.sockets
    unfold socketHistory at *
    simp only [history, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    generalize List.foldl _ _ h = past at first connected fd sent valid ⊢
    simp [call, read, parent, result, silent, first, connected, fd, sent, bytes, valid,
      Id.run, bind, pure, forIn]
    <;> rfl
  refine ⟨⟨?_, hist.1, ?_, ?_, ?_, ?_⟩, hist.2⟩
  · simpa [List.filter_append, call, read] using old.count
  all_goals rw [ops]
  · exact old.channel
  · exact old.connects
  · exact old.heartbeat
  · exact old.echo

end ProvableZdr.Gate.Proof.Boot
