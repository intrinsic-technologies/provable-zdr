import ProvableZdr.Gate.Contracts.Sink.Driver
import ProvableZdr.Gate.Contracts.Sink.Growth
import ProvableZdr.Gate.Proof.AttemptDrain

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls ProvableZdr.Spec ProvableZdr.Spec.Gate

/-- An accepted value-returning packet carries the kernel produced by its body. -/
theorem run_result_kernel {k : KernelData} {answers cpu result} {R : KernelData → Prop}
    (action : SysM (BitVec 64))
    (body : ∀ ctx value next, ctx.kernel = k → action.run ctx = .ok (value, next) → R next.kernel)
    (accepted : Syscalls.run k answers action cpu = .ok result) : R result.kernel := by
  unfold Syscalls.run Syscalls.runOutcome at accepted
  rw [StateT.run_map] at accepted
  generalize h : StateT.run action _ = run at accepted
  cases run with
  | error stop => cases accepted
  | ok pair =>
    obtain ⟨value, next⟩ := pair
    simp only [bind, Except.bind, Functor.map, Except.map] at accepted
    split at accepted
    · cases accepted
    · cases accepted; exact body _ _ _ rfl h

private theorem accepted_guard {c : Prop} [Decidable c] {x : Step.Result} {s : KernelState} {es : List Event}
    (accepted : (if c then Step.Result.reject else x) = .next s es) : x = .next s es := by
  split at accepted <;> first | contradiction | exact accepted

/-- Recover the actual syscall runner result selected by an accepted task
resume, including its final rseq transition guard. -/
theorem resume_run_result {s u : KernelState} {tid answers events}
    (accepted : Engine.step P s (.resume tid answers) = .next u events) :
    ∃ result, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok result ∧
      u.external = result.kernel := by
  simp only [Engine.step] at accepted
  have ran := accepted_guard (accepted_guard (accepted_guard accepted))
  cases run : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop => rw [run] at ran; cases stop <;> contradiction
  | ok result =>
    simp only [run,Rseq.guardTransition] at ran
    split at ran
    · cases ran; exact ⟨result,rfl,rfl⟩
    · contradiction

end ProvableZdr.Gate.Contracts.Sink
