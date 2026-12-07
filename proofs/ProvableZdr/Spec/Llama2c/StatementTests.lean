import ProvableZdr.Spec.Llama2c.Statements

namespace ProvableZdr.Spec.Llama2c.StatementTests
open LinuxUser LinuxUserPrelude

/-- A prefix can end at the trap before the kernel has cleared the child TID and emitted the exit. -/
example (s : KernelState) (tid : Tid) (task : Task) (present : s.external.task? tid = some task)
    (fault : Trap) : ExitPrefixAmong s tid [.trap tid fault] := by
  refine Or.inl ⟨task, present, ?_⟩
  intro e he
  exact ⟨fault, List.mem_singleton.mp he⟩

/-- A trap cannot authorize exit status 2, even for the same process. -/
example (s : KernelState) (tid : Tid) (pid : ProcessId) (fault : Trap) :
    ¬ ExitPrefixAmong s tid [.trap tid fault, .exit pid (.exited 2)] := by
  rintro (⟨_, _, traps⟩ | ⟨task, st, prefixEvents, _, allowed, _, events⟩)
  · obtain ⟨_, impossible⟩ := traps (.exit pid (.exited 2)) (by simp)
    cases impossible
  · have last := congrArg List.getLast? events
    have same : pid = task.process ∧ ExitStatus.exited 2 = st := by simpa using last
    rw [← same.2] at allowed
    simp [Outcome] at allowed

end ProvableZdr.Spec.Llama2c.StatementTests
