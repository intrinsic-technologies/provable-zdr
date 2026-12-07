import ProvableZdr.Gate.Contracts.Wire.SocketRoute
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire as io_acquire_eq

/-- Without a socket event, the ledger records only socket creation and a
positive heartbeat read. This covers blocked sends, connect retries and EOF. -/
theorem io_socket_history {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (noSocket : c.nr ≠ 41)
    (read : c.nr ≠ 0 ∨ c.result.any (· > 0) = false)
    (out : e.events.filterMap installed.vsock.output = []) :
    socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
  rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
  rcases read with other | empty <;>
    simp [io_acquire_eq, *, Id.run,pure]

/-- Checking the family, type, protocol and boot stage of an unsuccessful
socket call leaves the valid ledger intact. No descriptor is counted. -/
theorem socket_failure_history {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 41)
    (family : c.args.arg1 = 40) (kind : c.args.arg2 = 0x80001) (protocol : c.args.arg3 = 0)
    (failed : ∀ v, c.result = some v → v < 0)
    (free : (socketHistory installed (history h)).live = none)
    (phase : (socketHistory installed (history h)).creations = 0 ∨
      (socketHistory installed (history h)).creations = 1 ∧ (socketHistory installed (history h)).heartbeatClosed = true)
    (out : e.events.filterMap installed.vsock.output = []) :
    socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
  rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
  rw [out,List.foldl_nil]
  generalize eq : socketHistory installed (history h) = past at free phase ⊢
  cases past
  cases result : c.result with
  | none => rcases phase with zero | ⟨one,closed⟩ <;> simp_all [io_acquire_eq,Id.run,pure]
  | some v =>
    have below : ¬ 0 ≤ v := Int.not_le.mpr (failed v result)
    rcases phase with zero | ⟨one,closed⟩ <;> simp_all [io_acquire_eq,Id.run,pure]

end ProvableZdr.Gate.Proof.Boot
