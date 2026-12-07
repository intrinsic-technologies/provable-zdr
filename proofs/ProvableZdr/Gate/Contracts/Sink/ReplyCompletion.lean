import ProvableZdr.Gate.Contracts.Sink.Schedule
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUserProofs LinuxUser.Syscalls ProvableZdr.Spec ProvableZdr.Spec.Gate

/-- On a returned syscall the kernel restores user registers and checks pending
signals and rseq. On a blocked syscall it only deselects the parent. -/
theorem reply_completion_tables {s u : KernelState} {r : Result} {es}
    (outcome : (∃ value, r.outcome = .returns value) ∨ r.outcome = .blocked)
    (quiet : ∀ task, r.kernel.task? pid1 = some task → task.signalPending = false)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    pipeTables u.external = pipeTables r.kernel := by
  rcases outcome with ⟨value, returned⟩ | blocked
  · simp only [Engine.completeSyscall, returned, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_
    · exact absurd done_ LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? pid1 with
    | none => simp [caller] at done_
    | some t =>
      simp only [caller] at done_
      let resumed := Engine.resumeSyscall {s with external := r.kernel} t
        (Engine.returnFromSyscall t.entry value)
      have present : resumed.external.task? pid1 = some {t.task with phase := .user} := by
        simp [resumed, Engine.resumeSyscall, task?_setTask]
      exact deliver_quiet_tables (s := resumed) present (quiet t.task (Option.get_mem t.present)) done_
  · simp only [Engine.completeSyscall, blocked, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_
    · cases done_; rfl
    · split at done_ <;> try contradiction
      split at done_ <;> try contradiction
      cases done_; rfl

end ProvableZdr.Gate.Contracts.Sink
