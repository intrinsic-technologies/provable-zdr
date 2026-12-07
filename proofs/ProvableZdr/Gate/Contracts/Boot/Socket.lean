import ProvableZdr.Gate.Contracts.Boot.Connections

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Wire

/-- A completed AF_VSOCK socket acquisition records its actual installed
descriptor. The second acquisition requires the validated close of the first. -/
theorem socket_acquired {h : List Edge} {e : Edge} {c : Call} {fd : Nat} {id : SocketId}
    (old : ChannelFacts installed h) (call : e.call = some c)
    (nr : c.nr = 41) (parent : c.tid = pid1)
    (family : c.args.arg1 = 40) (kind : c.args.arg2 = 0x80001) (protocol : c.args.arg3 = 0)
    (result : c.result = some (Int.ofNat fd))
    (installedFd : (descriptorFile? e.after pid1 fd).bind installed.vsock.socketId = some id)
    (events : e.events.filterMap installed.vsock.output = [])
    (free : (socketHistory installed (history h)).live = none)
    (phase : (socketHistory installed (history h)).creations = 0 ∨
      (socketHistory installed (history h)).creations = 1 ∧
      (socketHistory installed (history h)).heartbeatClosed = true)
    (capacity : (h.filter fun e => e.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)).length < 2) :
    ChannelFacts installed (h ++ [e]) ∧
      (socketHistory installed (history (h ++ [e]))).live = some id ∧
      (socketHistory installed (history (h ++ [e]))).connected = false ∧
      (socketHistory installed (history (h ++ [e]))).creations =
        (socketHistory installed (history h)).creations + 1 := by
  have valid := old.sockets
  have hist : let a := socketHistory installed (history (h ++ [e]))
      a.valid = true ∧ a.live = some id ∧ a.connected = false ∧
      a.creations = (socketHistory installed (history h)).creations + 1 := by
    unfold socketHistory at free phase valid ⊢
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at free phase valid ⊢
    generalize List.foldl _ _ h = past at valid free phase ⊢
    rcases phase with count | ⟨count,closed⟩ <;>
      simp [*, Id.run, bind, pure, forIn]
  have ops : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,events]
  refine ⟨⟨?_, hist.1, ?_, ?_, ?_, ?_⟩, hist.2⟩
  · simp [List.filter_append, call, nr, result] at capacity ⊢
    omega
  all_goals rw [ops]
  · exact old.channel
  · exact old.connects
  · exact old.heartbeat
  · exact old.echo

end ProvableZdr.Gate.Proof.Boot
