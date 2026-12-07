import ProvableZdr.Gate.Proof.ReplyTransport
import ProvableZdr.Gate.Proof.BootModel
import LinuxUserProofs.VM.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUserProofs Spec Spec.Gate

/-- An accepted, quiet, returning reply installs the exact handler result,
restores the saved syscall context with the result, and exposes its events. -/
theorem returning_reply_state {s u : KernelState} {answers events value}
    {call : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result}
    (caller : s.external.pendingSyscall? pid1 = some call)
    (allow : Engine.seccompVerdict s.external call = .allow)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (ret : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false)
    (step : Engine.step P s (.reply answers) = .next u events) :
    ∃ c : KernelData.PendingSyscall r.kernel pid1,
      u = Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value) ∧ events = r.events := by
  simp only [Engine.step, call.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, caller, Engine.replySyscall, allow, ran, Engine.completeSyscall, ret, Rseq.guardTransition] at step
  split at step
  · split at step
    · exact absurd step LinuxLemmas.gap_ite_ne_next
    · cases got : r.kernel.pendingSyscall? pid1 with
      | none => simp [got] at step
      | some c =>
        simp only [got] at step
        let v := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
        have lookup : r.kernel.task? pid1 = some c.task := Option.get_mem c.present
        have task : v.external.task? pid1 = some {c.task with phase := .user} := by
          simp [v, Engine.resumeSyscall, task?_setTask]
        obtain ⟨pending, refresh⟩ := quiet _ lookup
        change Engine.deliverSignals P v pid1 r.events = .next u events at step
        rw [VM.deliverSignals_quiet (by simp [task]; exact pending) (by simp [task, refresh]) _ none] at step
        exact ⟨c, (Step.Result.next.inj step).1.symm, (Step.Result.next.inj step).2.symm⟩
  · contradiction

private theorem next_of_guard {guard : Bool} {result : Step.Result} {u events}
    (step : (if guard then .reject else result) = Step.Result.next u events) :
    result = .next u events := by
  cases guard <;> simp_all

/-- A resume changes the external kernel and emits the handler's events.
Its register effects are carried by the task in that kernel. -/
theorem accepted_resume_state {s u : KernelState} {tid answers events} {r : Syscalls.Result}
    (ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r)
    (step : Engine.step P s (.resume tid answers) = .next u events) :
    u = {s with external := r.kernel} ∧ events = r.events := by
  simp only [Engine.step] at step
  have result := next_of_guard (next_of_guard (next_of_guard step))
  rw [ran] at result
  dsimp only at result
  unfold Rseq.guardTransition at result
  split at result
  · exact ⟨(Step.Result.next.inj result).1.symm, (Step.Result.next.inj result).2.symm⟩
  · contradiction

end ProvableZdr.Gate.Proof
