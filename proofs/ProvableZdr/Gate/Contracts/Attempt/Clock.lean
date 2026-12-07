import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Spec.Gate.Session

/-! The session step at the clock sample before fork (SPEC §5.2 step 2), as closed equations.

This module imports only the session so the kernel has room to check these four equations;
leaving the `requestDeadlines` match inside a goal exhausts its memory. The proof pattern is
`prepared_failure_before_release`. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance as advance_clock_def

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "NoChild" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.noChild

variable {s : Session}

local notation "Emit" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.emit
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause

/-! The clock-sample steps are stated as closed equations, following
`prepared_failure_before_release`: reducing `advance` there with zeta, or leaving the
`requestDeadlines` match in a goal, exhausts the kernel's memory. -/

theorem advance_start_some {k : Keys} {i t x y : Nat} (ph : s.phase = .starting k i)
    (times : requestDeadlines t s.lifetimeMs = some (x, y)) :
    Advance s (.startTime t) = Emit {s with phase := .forking k i x y} (.launch i) := by
  conv =>
    lhs
    rw [advance_clock_def, ph]
    dsimp (config := { zeta := false }) only
  rw (config := {occs := .pos [1]}) [times]

theorem advance_start_none {k : Keys} {i t : Nat} (ph : s.phase = .starting k i)
    (times : requestDeadlines t s.lifetimeMs = none) : Advance s (.startTime t) = Pause s := by
  conv =>
    lhs
    rw [advance_clock_def, ph]
    dsimp (config := { zeta := false }) only
  rw (config := {occs := .pos [1]}) [times]

theorem advance_prepare_some {k : Keys} {i t x y : Nat} (ph : s.phase = .starting k i)
    (times : requestDeadlines t s.lifetimeMs = some (x, y)) :
    Advance s (.prepareFailed t) = NoChild s k i y := by
  conv =>
    lhs
    rw [advance_clock_def, ph]
    dsimp (config := { zeta := false }) only
  rw (config := {occs := .pos [1]}) [times]

theorem advance_prepare_none {k : Keys} {i t : Nat} (ph : s.phase = .starting k i)
    (times : requestDeadlines t s.lifetimeMs = none) : Advance s (.prepareFailed t) = Pause s := by
  conv =>
    lhs
    rw [advance_clock_def, ph]
    dsimp (config := { zeta := false }) only
  rw (config := {occs := .pos [1]}) [times]

end ProvableZdr.Gate.Contracts.Attempt
