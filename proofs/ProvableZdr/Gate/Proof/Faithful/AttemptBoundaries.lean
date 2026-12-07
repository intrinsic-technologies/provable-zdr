import ProvableZdr.Gate.Proof.ChildLifetime

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The child-lifetime accumulator is empty at the selected attempt's begin cut.

The launch-site proof supplies this fact from the previous attempt's completed
wait/reap, or from the boot boundary for the first attempt. -/
def AttemptBeginNoChild (base : List Edge) : Prop :=
  outstandingChild base = none

/-- Every PID-1 fork call in the selected attempt's prefix failed.

The launch-site proof supplies this fact from the monitor's first-fork rule and
the attempt boundary. -/
def AttemptPriorForksFail (prior : List Edge) : Prop :=
  ∀ e ∈ prior, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 57 →
    ∀ n, c.result = some n → n ≤ 0

end ProvableZdr.Gate.Proof
