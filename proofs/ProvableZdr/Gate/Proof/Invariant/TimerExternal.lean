import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Boot starts with no timer description, for every permitted boot input. -/
theorem timers_boot {b s} (loaded : sBoot installed gateElf b = some s) : NoTimerfd s.external :=
  loaded_no_timerfd loaded

/-- A clock tick on an unarmed source cannot have an accepted successor. -/
theorem timers_step_trigger {p s u id answers events} (old : VM.NoArmedTimer s.external)
    (step : Engine.step p s (.trigger id answers) = .next u events) : NoTimerfd u.external := by
  rw [VM.engine_trigger_unarmed id answers old] at step
  contradiction

theorem timers_step_network {p s u id event events} (old : NoTimerfd s.external)
    (step : Engine.step p s (.network id event) = .next u events) : NoTimerfd u.external :=
  network_no_timerfd old step

theorem timers_step_reapExternal {p s u pid events} (old : NoTimerfd s.external)
    (step : Engine.step p s (.reapExternal pid) = .next u events) : NoTimerfd u.external :=
  reap_no_timerfd old step

end ProvableZdr.Gate.Proof.Timerfd
