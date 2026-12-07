import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # The engine's parts from the invariant

`Parts h s` and its archive at every earlier edge both come from `Invariant installed h s w`:
the source facts carry every component, the PID-1 table included (it is the last conjunct of
`Pid1Frames`). So a row holds at every reachable state with no further premise beyond its own
(`Row.holds`, `Row.holds_regs`). This file sits above `Machine/Invariant.lean`; the engine itself
stays below `Machine/Extra.lean`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine

namespace Sub.Kept

/-- The engine's parts at a reachable state. -/
theorem parts_of_inv {h s w} (inv : Invariant installed h s w) : Parts h s :=
  have src := inv.sourceFacts
  ⟨src.machine, src.extra.prefixData src.machine, src.extra.noKvmDevice, src.extra.liveFrames,
    src.extra.stack, src.extra.stop, src.extra.pid1Frames, src.extra.pid1Frames.2.2.2.2, src.extra.pid1Calls⟩

/-- The engine's parts at the source of every earlier edge. -/
theorem past_of_inv {h s w} (inv : Invariant installed h s w) :
    ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := by
  intro pre x tail split
  obtain ⟨c, inv'⟩ := inv_split inv split
  exact parts_of_inv inv'

/-- A closed row with its by-hand stores, call buffers and dead spans holds at every reachable
state. -/
theorem Row.holds (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc)
    (calls : ∀ p ∈ r.live, CallMisses r p)
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) : r.Holds h s :=
  Row.holds_of_parts r closed hand calls never inv (parts_of_inv inv) (past_of_inv inv)

/-- A closed row that keeps registers only holds at every reachable state. -/
theorem Row.holds_regs (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc) (noBytes : r.bytes = [])
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) : r.Holds h s :=
  Row.holds_of_regs r closed hand noBytes never inv (parts_of_inv inv) (past_of_inv inv)

end Sub.Kept
end ProvableZdr.Gate.Proof
