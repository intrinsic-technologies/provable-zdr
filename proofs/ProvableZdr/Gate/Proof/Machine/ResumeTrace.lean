import ProvableZdr.Gate.Proof.Machine.ChildResume

namespace ProvableZdr.Gate.Proof.Resume
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Transfers

/-- Stack growth preserves the tables used to classify the file, and a KVM-free
retry has no driver resources to sweep when it returns. -/
structure RetrySurroundings (k g m u : KernelData) (tid : Tid) : Prop where
  before : Contracts.Attempt.SameTables k g
  away : k.current ≠ some tid
  after : VM.NoKvm m → u = m

/-- Stack growth precedes a single retry trace, and driver release may follow it. -/
theorem resume_trace_full {k : KernelData} {tid : Tid} {answers cpu result}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (waits : ∀ task entry wait, k.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) :
    ∃ g m task entry wait, Quiet k g ∧ Quiet m result.kernel ∧
      k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      Resumed k result.kernel tid task entry ∧ RetryTrace g m tid task entry wait ∧
      RetrySurroundings k g m result.kernel tid := by
  obtain ⟨v, last, body, kernel⟩ := run_value ran
  rw [kernel]
  unfold Syscalls.resume at body
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ OnlyVsockSockets g ∧ Contracts.Attempt.SameTables k g)
    (Q := fun u => ∃ g m task entry wait, Quiet k g ∧ Quiet m u ∧
      k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      Resumed k u tid task entry ∧ RetryTrace g m tid task entry wait ∧
      RetrySurroundings k g m u tid) _ _ ⟨.refl k, sockets, .refl _⟩ body
  · intro g id start count permissions kind held
    refine ⟨held.1.trans (Quiet.grow g id start count permissions kind), ?_,
      held.2.2.trans (Contracts.Attempt.sameTables_grow ..)⟩
    unfold StackGrowth.grow
    split <;> exact held.2.1
  · intro c last value held ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_, mid, stepRan, tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by
      simp only [KernelData.task?, held.1.tasks]
    obtain ⟨task, entry, wait, found, phase, away, rows, trace⟩ :=
      resumeStep_trace ((Handled.of_quiet held.1).ready ready) held.2.1
        (fun t e w hit => waits t e w (lookup ▸ hit)) stepRan
    have tail := run_get_bind tail
    split at tail
    · obtain ⟨_, last, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have frame := Quiets.driver _ sweep
      refine ⟨_, _, _, _, _, held.1, frame, lookup ▸ found, phase, (rows.after_quiet held.1).quiet frame, trace,
        held.2.2, fun chosen => away (held.1.current.trans chosen), ?_⟩
      intro noKvm
      have skip (space) : (Driver.releaseUnheld space).run mid = .ok ((), mid) :=
        VM.releaseUnheld_run_of_allKvmReferenced space mid noKvm.allKvmReferenced
      rw [skip] at sweep
      cases sweep
      rfl
    · cases tail
      exact ⟨_, _, _, _, _, held.1, .refl _, lookup ▸ found, phase, rows.after_quiet held.1, trace,
        held.2.2, fun chosen => away (held.1.current.trans chosen), fun _ => rfl⟩

/-- Stack growth precedes a single retry trace, and driver release may follow it. -/
theorem resume_trace {k : KernelData} {tid : Tid} {answers cpu result}
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (waits : ∀ task entry wait, k.task? tid = some task →
      task.phase = .blocked entry wait → GateWait wait)
    (ran : Syscalls.run k answers (Syscalls.resume tid) cpu = .ok result) :
    ∃ g m task entry wait, Quiet k g ∧ Quiet m result.kernel ∧
      k.task? tid = some task ∧ task.phase = .blocked entry wait ∧
      Resumed k result.kernel tid task entry ∧ RetryTrace g m tid task entry wait := by
  obtain ⟨g, m, t, e, w, pre, post, row, phase, history, trace, _⟩ := resume_trace_full ready sockets waits ran
  exact ⟨g, m, t, e, w, pre, post, row, phase, history, trace⟩

end ProvableZdr.Gate.Proof.Resume
