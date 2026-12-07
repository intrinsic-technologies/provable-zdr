import ProvableZdr.Gate.Contracts.Wire.Syscall

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- An observed packet on the connected session socket preserves the
socket-lifetime and channel invariants, including the earlier heartbeat. -/
theorem first_packet_channels {h : List Edge} {e : Edge} {c id bytes}
    (old : ChannelFacts installed h) (call : e.call = some c) (write : c.nr = 1)
    (actor : e.actor = some pid1) (events : e.events = [.socketOutput id (.stream bytes)])
    (route : (channels (vsockOut installed.vsock (history h))).active.lookup id = some 5000)
    (connected : (socketHistory installed (history h)).connected = true)
    (live : (socketHistory installed (history h)).live = some id)
    (second : (socketHistory installed (history h)).creations = 2) :
    ChannelFacts installed (h ++ [e]) := by
  have ch := session_packet actor events route
  have hist : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    unfold socketHistory
    rw [List.foldl_append]
    generalize oldHistory : List.foldl _ _ h = past
    change (socketHistory installed (history h)).connected = true at connected
    have same : socketHistory installed (history h) = past := oldHistory
    rw [same] at connected live second
    have ops : e.events.filterMap installed.vsock.output = [.stream id (octets bytes)] := by
      simp [events, installed, vsockAPI]
    simp only [List.foldl_cons, List.foldl_nil, call, write, ops]
    simp only [show ((1 : Nat) == 41) = false by decide, show ((1 : Nat) == 0) = false by decide,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.forIn_cons, List.forIn_nil,
      actor, connected, live, second, beq_self_eq_true, Bool.and_true, bind_pure_comp, pure_bind]
    change {past with creations := 2, live := some id, connected := true} = past
    rw [← second, ← live, ← connected]
  refine ⟨?_, hist ▸ old.sockets, ?_, ?_, ?_, ?_⟩
  · simpa [List.filter_append, call, write] using old.count
  · rw [ch]; exact old.channel
  · rw [ch]; exact old.connects
  · rw [ch]; exact old.heartbeat
  · rw [ch]; exact old.echo

end ProvableZdr.Gate.Contracts.Wire
