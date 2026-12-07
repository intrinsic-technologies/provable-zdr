import ProvableZdr.Gate.Proof.Machine.ResumeTrace

/-! `resume_trace_full` with the grown kernel kept exact: stack growth before a retry changes only
the address spaces and their backing, so the retry body starts from the source's task, file,
socket and pipe tables. -/

namespace ProvableZdr.Gate.Proof.Resume
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Transfers

/-- Stack growth precedes a single retry trace, which starts from the source with only its spaces
and backing grown; a KVM-free retry has no driver release after it. -/
theorem resume_trace_grown {k : KernelData} {tid : Tid} {answers cpu result}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (waits : ∀ task entry wait, k.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) :
    ∃ g m task entry wait, g = {k with spaces := g.spaces, backing := g.backing} ∧ Quiet k g ∧
      k.task? tid = some task ∧ task.phase = .blocked entry wait ∧ RetryTrace g m tid task entry wait ∧
      k.current ≠ some tid ∧ (VM.NoKvm m → result.kernel = m) := by
  obtain ⟨v, last, body, kernel⟩ := run_value ran
  rw [kernel]
  unfold Syscalls.resume at body
  apply Installs.retry_fields
    (P := fun g => (Quiet k g ∧ OnlyVsockSockets g ∧ Contracts.Attempt.SameTables k g) ∧
      g = {k with spaces := g.spaces, backing := g.backing})
    (Q := fun u => ∃ g m task entry wait, g = {k with spaces := g.spaces, backing := g.backing} ∧ Quiet k g ∧
      k.task? tid = some task ∧ task.phase = .blocked entry wait ∧ RetryTrace g m tid task entry wait ∧
      k.current ≠ some tid ∧ (VM.NoKvm m → u = m)) _ _ ⟨⟨.refl k, sockets, .refl _⟩, rfl⟩ body
  · intro g id start count permissions kind held
    refine ⟨⟨held.1.1.trans (Quiet.grow g id start count permissions kind), ?_,
      held.1.2.2.trans (Contracts.Attempt.sameTables_grow ..)⟩, ?_⟩
    · unfold StackGrowth.grow
      split <;> exact held.1.2.1
    · have prior := held.2
      unfold StackGrowth.grow
      split
      · exact prior
      · rw [prior]; rfl
  · intro c last value held ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_, mid, stepRan, tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by
      simp only [KernelData.task?, held.1.1.tasks]
    obtain ⟨task, entry, wait, found, phase, away, _, trace⟩ :=
      resumeStep_trace ((Handled.of_quiet held.1.1).ready ready) held.1.2.1
        (fun t e w hit => waits t e w (lookup ▸ hit)) stepRan
    have tail := run_get_bind tail
    split at tail
    · obtain ⟨_, last, sweep, fin⟩ := run_bind_ok tail
      cases fin
      refine ⟨_, _, _, _, _, held.2, held.1.1, lookup ▸ found, phase, trace,
        fun chosen => away (held.1.1.current.trans chosen), ?_⟩
      intro noKvm
      have skip (space) : (Driver.releaseUnheld space).run mid = .ok ((), mid) :=
        VM.releaseUnheld_run_of_allKvmReferenced space mid noKvm.allKvmReferenced
      rw [skip] at sweep
      cases sweep
      rfl
    · cases tail
      exact ⟨_, _, _, _, _, held.2, held.1.1, lookup ▸ found, phase, trace,
        fun chosen => away (held.1.1.current.trans chosen), fun _ => rfl⟩

end ProvableZdr.Gate.Proof.Resume
