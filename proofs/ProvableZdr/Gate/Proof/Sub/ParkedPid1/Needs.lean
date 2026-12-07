import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Attempt.Premises
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-! Kernel and monitor premises for the four non-quiet launch transports.

These are deliberately independent Props. The CFG proofs can provide them from
their site walks, while the transport theorems consume them without hiding a
kernel-state assumption in an attempt or lifetime proof.
-/

/- The gate's successful SIGKILL call and the child-live predicate used by the
   deadline-prefix theorem. -/

/- A delivered kill cuts the attempt at the complete pre-kill prefix. The
   alternative undelivered-kill frame is supplied separately by the SIGKILL
   owner when the child was already dead. -/

/- An undelivered successful kill leaves the deadline prefix unchanged. -/

/-/ On an EOF row, every earlier PID-1 edge in the selected monitor attempt
    has the BeforeWait reader frame needed by the frozen drain proof. -/

/- The remaining drain branch is a projection first created by the current
   child edge.  The mode records the two ways that can happen. -/
def FreshProjectionDrain : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision}
    {es : List Event} {tid : Tid} {i : Nat} {q : Attempt} {run : ChildRun},
    Invariant installed h s w → MachineInv s → engineTurn s d = false →
    actor s d = some tid → tid ≠ pid1 → Engine.step P s d = .next u es →
    ChildFrame ⟨s, d, u, es⟩ → Emitting h s d →
    (monAt installed h).attempts[i]? = some q →
    childProjection (history h) q = none →
    childProjection (history (h ++ [⟨s, d, u, es⟩])) q = some run →
    ((∃ cut,
        deadlinePrefix tid (attemptEdges (history h) q) = none ∧
        deadlinePrefix tid (attemptEdges (history (h ++ [⟨s, d, u, es⟩])) q) = some cut) ∨
      (∃ status, Event.exit tid.toProcessId status ∈ es)) →
    ∃ reader, AttemptDrain (history (h ++ [⟨s, d, u, es⟩])) q run reader ∧
      (q.drained = true →
        OutputReader (history (h ++ [⟨s, d, u, es⟩])) q run.sink reader ∧
          ∀ e, beforeChild (history (h ++ [⟨s, d, u, es⟩])) q run.tid e →
            e.actor = some pid1 → BeforeWait e run.sink reader)

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
