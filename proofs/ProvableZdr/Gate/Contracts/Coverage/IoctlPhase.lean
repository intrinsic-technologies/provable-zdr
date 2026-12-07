import ProvableZdr.Gate.Contracts.Coverage.BlockedWait

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser

/-- Until PID 1's NSM ioctl returns, its saved entry belongs to the selected pending task.
The NSM driver never puts this call on a wait queue. -/
def IoctlPending (s : KernelState) : Prop :=
  ∀ {task entry}, s.external.task? pid1 = some task → Engine.syscallNumber entry.context = 16 →
    (task.phase = .syscall entry ∨ ∃ w, task.phase = .blocked entry w) →
    s.external.current = some pid1 ∧ task.phase = .syscall entry

theorem IoctlPending.boot {b s} (loaded : sBoot installed gateElf b = some s) : IoctlPending s := by
  obtain ⟨task, found, live⟩ := (boot_pid1_process loaded).2
  intro t entry row _ saved
  cases Option.some.inj (found.symm.trans row)
  rw [live] at saved
  rcases saved with impossible | ⟨_, impossible⟩ <;> contradiction

theorem IoctlPending.of_same {s u : KernelState} (old : IoctlPending s)
    (task : u.external.task? pid1 = s.external.task? pid1) (current : u.external.current = s.external.current) :
    IoctlPending u := by
  intro t e row number saved
  obtain ⟨selected, pending⟩ := old (task ▸ row) number saved
  exact ⟨current.trans selected, pending⟩

theorem IoctlPending.noBlock {s : KernelState} (old : IoctlPending s) {task entry wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    Engine.syscallNumber entry.context ≠ 16 := by
  intro number
  have pending := (old found number (.inr ⟨wait, phase⟩)).2
  rw [phase] at pending
  contradiction

end ProvableZdr.Gate.Proof.Coverage
