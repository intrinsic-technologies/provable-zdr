import ProvableZdr.Gate.Contracts.Boot.Heartbeat
import ProvableZdr.Gate.Contracts.Wire.SocketRoute

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

/-- The read byte has been checked before the gate closes the first socket.
This close is the event which authorizes acquisition of the session socket. -/
theorem heartbeat_close {h : List Edge} {e : Edge} {c : Call} {id : Nat}
    (old : ChannelFacts installed h) (call : e.call = some c) (close : c.nr = 3)
    (actor : e.actor = some pid1)
    (packet : e.events.filterMap installed.vsock.output = [.close id])
    (route : (channels (vsockOut installed.vsock (history h))).active.lookup id = some 9000)
    (first : (socketHistory installed (history h)).creations = 1)
    (live : (socketHistory installed (history h)).live = some id)
    (sent : (socketHistory installed (history h)).heartbeatWritten = octets [0xb7])
    (echo : (socketHistory installed (history h)).echo = octets [0xb7]) :
    ChannelFacts installed (h ++ [e]) ∧
      (socketHistory installed (history (h ++ [e]))).heartbeatClosed = true ∧
      (socketHistory installed (history (h ++ [e]))).live = none := by
  let ch := channels (vsockOut installed.vsock (history h))
  have ops : vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) ++ [(some pid1, .close id)] := by
    simp [vsockOut, packet, actor]
  have next : channels (vsockOut installed.vsock (history (h ++ [e]))) =
      {ch with active := ch.active.filter (fun p => p.1 != id)} := by
    rw [ops]
    unfold channels
    rw [List.foldl_append]
    change (if (some pid1 == some pid1 && (ch.active.lookup id).isSome) = true then _ else _) = _
    change ch.active.lookup id = some 9000 at route
    rw [route]
    rfl
  have valid := old.sockets
  have hist : let after := socketHistory installed (history (h ++ [e]))
      after.valid = true ∧ after.heartbeatClosed = true ∧ after.live = none := by
    unfold socketHistory at *
    simp only [history, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    generalize List.foldl _ _ h = past at first live sent echo valid ⊢
    simp [call, close, packet, actor, first, live, sent, echo, valid, Id.run, bind, pure, forIn]
    <;> rfl
  refine ⟨⟨?_, hist.1, ?_, ?_, ?_, ?_⟩, hist.2⟩
  · simpa [List.filter_append, call, close] using old.count
  all_goals rw [next]
  · exact old.channel
  · exact old.connects
  · exact old.heartbeat
  · exact old.echo

/-- Accept the two connect events in order. The second port requires the
previous heartbeat byte, and each connection uses a fresh live socket. -/
theorem boot_connect {h : List Edge} {e : Edge} {c : Call} {id : Nat} (second : Bool)
    (old : ChannelFacts installed h) (call : e.call = some c) (connect : c.nr = 42)
    (actor : e.actor = some pid1)
    (packet : e.events.filterMap installed.vsock.output =
      [.connect id 3 (if second then 5000 else 9000) false])
    (fresh : (channels (vsockOut installed.vsock (history h))).active.lookup id = none)
    (prior : (channels (vsockOut installed.vsock (history h))).connects =
      (if second then [9000] else []))
    (sent : second = true → (channels (vsockOut installed.vsock (history h))).heartbeat = octets [0xb7])
    (created : (socketHistory installed (history h)).creations = (if second then 2 else 1))
    (live : (socketHistory installed (history h)).live = some id)
    (unconnected : (socketHistory installed (history h)).connected = false) :
    ChannelFacts installed (h ++ [e]) ∧
      (channels (vsockOut installed.vsock (history (h ++ [e])))).active.lookup id =
        some (if second then 5000 else 9000) ∧
      rawAt installed (h ++ [e]) = rawAt installed h := by
  let port : Nat := if second then 5000 else 9000
  let ch := channels (vsockOut installed.vsock (history h))
  have ops : vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) ++ [(some pid1, .connect id 3 port false)] := by
    simp [vsockOut, packet, actor, port]
  have next : channels (vsockOut installed.vsock (history (h ++ [e]))) =
      {ch with active := (id,port) :: ch.active, connects := ch.connects ++ [port]} := by
    rw [ops]
    unfold channels
    rw [List.foldl_append]
    change (if _ || (ch.active.lookup id).isSome then _ else _) = _
    change ch.active.lookup id = none at fresh
    rw [fresh]
    rfl
  have valid := old.sockets
  have hist : (socketHistory installed (history (h ++ [e]))).valid = true := by
    unfold socketHistory at *
    simp only [history, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    generalize List.foldl _ _ h = past at created live unconnected valid ⊢
    cases second <;> simp_all [Id.run, bind, pure, forIn]
    all_goals rfl
  have session := congrArg Channels.session next
  refine ⟨⟨?_, hist, ?_, ?_, ?_, ?_⟩, ?_, session⟩
  · simpa [List.filter_append, call, connect] using old.count
  · rw [next]; exact old.channel
  · rw [next]; change ch.connects ++ [port] <+: _
    change ch.connects = _ at prior
    rw [prior]; cases second <;> decide
  · rw [next]; exact old.heartbeat
  · rw [next]
    change 5000 ∈ ch.connects ++ [port] → _
    change ch.connects = _ at prior
    rw [prior]
    cases second
    · intro hit; simp [port] at hit
    · exact fun _ => sent rfl
  · rw [next]; simp [List.lookup, port]

end ProvableZdr.Gate.Proof.Boot
