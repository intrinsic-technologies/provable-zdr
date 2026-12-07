import ProvableZdr.Gate.Proof.Machine.Extra.WaitCallNumbers
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.EngineSafety
import ProvableZdr.Gate.Proof.Machine.Invariant

/-! `WaitCallNumbers` at every invariant state. PID 1 and the gate's forked copy take the number
from `KernelStop.blocked` (`ParentWaitArgs` and `childWait`). The exec'ed engine never waits
(`EngineReplay.noWaiting` with the engine prefix theorem `Engine.prefixConfined`). -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser

/-- PID 1's wait shapes fix the number of a pipe write. -/
theorem WaitCallNumber.of_parent {entry w} (args : Extra.KernelStop.ParentWaitArgs entry w) :
    WaitCallNumber w (Engine.syscallNumber entry.context).toNat := by
  cases w with
  | pipeWrite => exact .inl (by rw [show Engine.syscallNumber entry.context = 1 from args]; rfl)
  | pipeWritev => rw [show Engine.syscallNumber entry.context = 20 from args]; rfl
  | _ => trivial

/-- The forked gate copy waits only in `pause` or its scalar status `write`. -/
theorem WaitCallNumber.of_child {entry w} (args : Extra.KernelStop.childWait entry w) :
    WaitCallNumber w (Engine.syscallNumber entry.context).toNat := by
  rcases args with ⟨_, rfl⟩ | ⟨nr, f, b, n, d, rfl⟩
  · trivial
  · exact .inl (by rw [nr]; rfl)

/-- The carried stop record covers PID 1 and the gate copy; the engine replay rules out a
blocked engine. -/
theorem WaitCallNumbers.of_stop {h s} (stop : Extra.KernelStop h s) (replay : Extra.EngineReplay h s)
    (safe : Llama2c.PrefixConfined engineElf) : WaitCallNumbers s := by
  intro tid task entry w found phase
  by_cases scope : tid = pid1 ∨ childExecutable s tid ≠ some 4
  · obtain ⟨_, _, child, parent⟩ := stop.blocked tid task entry w found phase scope
    by_cases init : tid = pid1
    · exact WaitCallNumber.of_parent (parent init)
    · exact WaitCallNumber.of_child (child init)
  · simp only [not_or, ne_eq, Decidable.not_not] at scope
    exact (replay.noWaiting safe scope.1 found scope.2 entry (.inl ⟨w, phase⟩)).elim

end ProvableZdr.Gate.Proof.Quiet.Handlers
