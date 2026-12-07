import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.Stages
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Fresh
import ProvableZdr.Gate.Contracts.Boot.EmissionMonitor
import ProvableZdr.Gate.Contracts.Boot.AttestPhase

/-! # Boot ledger: the stage and the observer across a heartbeat-transfer edge

* `quiet_stage`: a PID-1 call other than `socket` and `read` (or a `read` that returned no byte)
  emitting nothing keeps any stage.
* `sent_stage`: PID 1's write emitting `0xb7` on the connected heartbeat socket moves `connected`
  to `sent`.
* `write_phase`: a PID-1 `write` emitting nothing keeps the observer's phase in `.attest`. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude

expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit as k2d_emit_eq

theorem quiet_stage {h : List Edge} {e : Edge} {c : Call} {st : Stage}
    (call : e.call = some c) (noSocket : c.nr ≠ 41)
    (read : c.nr ≠ 0 ∨ c.result.any (· > 0) = false)
    (out : e.events.filterMap installed.vsock.output = []) (old : st.Holds h) :
    st.Holds (h ++ [e]) ∧ socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
  obtain ⟨hist, chan, count⟩ := old
  have same := io_socket_history (h := h) call noSocket read out
  refine ⟨⟨same.trans hist, (congrArg channels (K2c.vsockOut_quiet out)).trans chan, ?_⟩, same⟩
  rw [List.filter_append, List.length_append, count]
  simp [call, noSocket]

theorem sent_stage {h : List Edge} {e : Edge} {c : Call} {id : Nat}
    (call : e.call = some c) (nr : c.nr = 1) (actor : e.actor = some pid1)
    (packet : e.events.filterMap installed.vsock.output = [.stream id (octets [0xb7])])
    (old : (Stage.connected id).Holds h) : (Stage.sent id).Holds (h ++ [e]) := by
  obtain ⟨hist, chan, count⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
    rw [packet, hist]
    simp [io_acquire_eq, call, nr, Stage.sockets, Id.run, pure]
    rw [k2d_emit_eq]
    simp [actor]
  · have ops : vsockOut installed.vsock (history (h ++ [e])) =
        vsockOut installed.vsock (history h) ++ [(some pid1, .stream id (octets [0xb7]))] := by
      simp [vsockOut, packet, actor]
    rw [ops]
    unfold channels
    rw [List.foldl_append]
    change channels (vsockOut installed.vsock (history h)) = _ at chan
    unfold channels at chan
    rw [chan]
    simp [Stage.channels]
  · rw [List.filter_append, List.length_append, count]
    simp [call, nr, Stage.acquired]

theorem write_phase {a : Monitor} {e : Edge} {c : Call} (call : e.call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 1) (phase : a.session.phase = .attest) (idle : a.active = none)
    (out : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (observe installed a e).session.phase = a.session.phase := by
  have ns := nsm_silent log
  cases hf : e.callFile c with
  | none =>
    cases res : c.result <;>
      simp [observe, call, pid, nr, out, ns, hf, phase, idle, res, boot_file_step_eq, Id.run,
        bind, pure, forIn] <;> (repeat' split) <;> first | exact phase | rfl
  | some f =>
    cases res : c.result <;>
      simp [observe, call, pid, nr, out, ns, hf, phase, idle, res, boot_file_step_eq, Id.run,
        bind, pure, forIn] <;> (repeat' split) <;> first | exact phase | rfl

end ProvableZdr.Gate.Proof.Boot.K2d
