import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Contracts.Boot.IoLedger

/-! # Boot ledger: the stage across a `socket` edge -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
open Spec Spec.Gate LinuxUser LinuxUserPrelude

theorem vsockOut_quiet {h : List Edge} {e : Edge}
    (out : e.events.filterMap installed.vsock.output = []) :
    vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
  simp [vsockOut, history, out]

/-- A successful measured `socket` moves `fresh` to `created id` and `closed` to `session id`. -/
theorem socket_stage {h : List Edge} {e : Edge} {c : Call} {n id : Nat} (second : Bool)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 41)
    (family : c.args.arg1 = 40) (kind : c.args.arg2 = 0x80001) (protocol : c.args.arg3 = 0)
    (result : c.result = some (Int.ofNat n))
    (fd : (descriptorFile? e.after pid1 n).bind installed.vsock.socketId = some id)
    (out : e.events.filterMap installed.vsock.output = [])
    (old : (if second then Stage.closed else Stage.fresh).Holds h) :
    (if second then Stage.session id else Stage.created id).Holds (h ++ [e]) := by
  obtain ⟨hist, chan, count⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
    rw [out, List.foldl_nil, hist]
    cases second <;>
      simp [io_acquire_eq, call, pid, nr, family, kind, protocol, result, fd, Stage.sockets, Id.run, pure]
  · rw [vsockOut_quiet out, chan]
    cases second <;> rfl
  · rw [List.filter_append, List.length_append, count]
    cases second <;> simp [call, nr, result, Stage.acquired]

/-- A `socket` edge that installs no socket keeps the stage (`fresh` or `closed`). -/
theorem socket_stage_failed {h : List Edge} {e : Edge} {c : Call} (second : Bool)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 41)
    (family : c.args.arg1 = 40) (kind : c.args.arg2 = 0x80001) (protocol : c.args.arg3 = 0)
    (failed : ∀ v, c.result = some v → v < 0)
    (out : e.events.filterMap installed.vsock.output = [])
    (old : (if second then Stage.closed else Stage.fresh).Holds h) :
    (if second then Stage.closed else Stage.fresh).Holds (h ++ [e]) ∧
      socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
  obtain ⟨hist, chan, count⟩ := old
  have same : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    apply socket_failure_history call pid nr family kind protocol failed _ _ out
    · rw [hist]; cases second <;> rfl
    · rw [hist]; cases second <;> simp [Stage.sockets]
  refine ⟨⟨same.trans hist, (congrArg channels (vsockOut_quiet out)).trans chan, ?_⟩, same⟩
  rw [List.filter_append, List.length_append, count]
  have none : (([e].filter fun e => e.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0))).length = 0 := by
    cases r : c.result with
    | none => simp [call, r]
    | some v =>
      have := failed v r
      simp [call, r]; omega
  rw [none]; rfl

end ProvableZdr.Gate.Proof.Boot.K2c
