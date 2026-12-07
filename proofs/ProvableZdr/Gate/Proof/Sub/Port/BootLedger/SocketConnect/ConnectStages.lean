import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.Stages

/-! # Boot ledger: the stage across a `connect` edge -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
open Spec Spec.Gate LinuxUser LinuxUserPrelude

expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit as k2c_emit_eq

/-- A `connect` edge that emits nothing keeps the socket history. -/
theorem connect_history_quiet {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (nr : c.nr = 42)
    (out : e.events.filterMap installed.vsock.output = []) :
    socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) :=
  io_socket_history call (by omega) (.inl (by omega)) out

/-- A `connect` edge that emits nothing keeps every stage. -/
theorem connect_stage_quiet {h : List Edge} {e : Edge} {c : Call} {st : Stage}
    (call : e.call = some c) (nr : c.nr = 42)
    (out : e.events.filterMap installed.vsock.output = []) (old : st.Holds h) :
    st.Holds (h ++ [e]) := by
  obtain ⟨hist, chan, count⟩ := old
  refine ⟨(connect_history_quiet call nr out).trans hist, (congrArg channels (vsockOut_quiet out)).trans chan, ?_⟩
  rw [List.filter_append, List.length_append, count]
  simp [call, nr]

/-- PID 1's measured connect moves `created id` to `connected id` and `session id` to
`sessionConnected id`. -/
theorem connect_stage {h : List Edge} {e : Edge} {c : Call} {id : Nat} (second : Bool)
    (call : e.call = some c) (nr : c.nr = 42) (actor : e.actor = some pid1)
    (out : e.events.filterMap installed.vsock.output =
      [.connect id 3 (if second then 5000 else 9000) false])
    (old : (if second then Stage.session id else Stage.created id).Holds h) :
    (if second then Stage.sessionConnected id else Stage.connected id).Holds (h ++ [e]) := by
  obtain ⟨hist, chan, count⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
    rw [out]
    have acq : (privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire)
        installed (socketHistory installed (history h)) e = socketHistory installed (history h) := by
      simp [io_acquire_eq, call, nr, Id.run, pure]
    rw [acq, hist]
    cases second <;> simp [k2c_emit_eq, actor, Stage.sockets, Id.run, pure]
  · have ops : vsockOut installed.vsock (history (h ++ [e])) =
        vsockOut installed.vsock (history h) ++
          [(some pid1, .connect id 3 (if second then 5000 else 9000) false)] := by
      simp [vsockOut, out, actor]
    rw [ops]
    unfold channels
    rw [List.foldl_append]
    change channels (vsockOut installed.vsock (history h)) = _ at chan
    unfold channels at chan
    rw [chan]
    cases second <;> rfl
  · rw [List.filter_append, List.length_append, count]
    cases second <;> simp [call, nr, Stage.acquired]

/-- A connect emission keeps the session stream. -/
theorem raw_connect {h : List Edge} {e : Edge} {id cid port : Nat} {flag : Bool}
    (out : e.events.filterMap installed.vsock.output = [.connect id cid port flag]) :
    rawAt installed (h ++ [e]) = rawAt installed h := by
  have ops : vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) ++ [(e.actor, .connect id cid port flag)] := by
    simp [vsockOut, out]
  show (channels _).session = (channels _).session
  rw [ops]
  unfold channels
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> rfl

end ProvableZdr.Gate.Proof.Boot.K2c
