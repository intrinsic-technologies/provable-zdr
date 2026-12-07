import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Proof.Invariant

/-! The outstanding child's process stays in the table until PID 1 collects it.

`ChildLifetime.domain` bounds the tables from above only. This statement is the lower bound
for the case used downstream: while no PID-1 `wait4` has returned a negative value, the
outstanding child's process is present. A failed `wait4` can reap and then fault on the status
copy, which leaves the child outstanding with no process, so the premise is needed.

`Src` is the record the routed slot rows read at a source (to become `Sub.Kept.Parts`); it is
required at the state and at every earlier source. The definition imports nothing above
`ChildLifetime` and `Invariant`, so consumers can state it as a hypothesis. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser

/-- While no PID-1 `wait4` in `h` has returned a negative value, the outstanding child's
process is in the table. -/
def ChildPresentNoFailedWait (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Src h s →
    (∀ {pre : List Edge} {x : Edge} {tail : List Edge}, h = pre ++ x :: tail → Src pre x.before) →
    ∀ tid : Tid, outstandingChild h = some tid →
    (∀ x ∈ h, ∀ (c : Call) (n : Int), x.call = some c → c.tid = pid1 → c.nr = 61 →
      c.result = some n → 0 ≤ n) →
    (s.external.process? tid.toProcessId).isSome = true

end ProvableZdr.Gate.Proof.Sub.MTruncate
