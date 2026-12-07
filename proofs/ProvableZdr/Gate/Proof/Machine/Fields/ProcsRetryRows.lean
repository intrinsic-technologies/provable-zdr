import ProvableZdr.Gate.Proof.Machine.ProcessResume

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- While the body borrows the CPU, validate the intermediate table with the
selection that the recorder will restore. This keeps an unrelated pending fork visible. -/
theorem started_facts {k : KernelData} {tid task entry wait child}
    (old : Facts k child) (found : k.task? tid = some task)
    (blocked : task.phase = .blocked entry wait) (off : k.current ≠ some tid) :
    Facts {Resume.started k tid task entry with current := k.current} child := by
  have rows := (Bool.and_eq_true_iff.mp old.tasks).2
  have row := List.all_eq_true.mp rows (tid,task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have valid : k.taskWaitValid wait = true := by
    simpa only [blocked] using (Bool.and_eq_true_iff.mp row).2
  exact offcurrent_phase old found off (blocked ▸ .blocked entry wait valid
    (old.waits tid task entry wait found blocked)) (.calling entry)

/-- The recorder rewrites the selected task's row without checking its phase (lean-x86). The
caller supplies that the task is not exiting (`LinuxLemmas.ResumeCurrent.returns_live`) and not finishing
an `execve`. -/
theorem record_return {mid committed : KernelData} {tid sel wait entry value child}
    (old : Facts {mid with current := sel} child) (off : sel ≠ some tid)
    (active : mid.current = some tid) (rec : Resume.Recorded wait entry mid (.returns value) committed)
    (live : ∀ t, mid.currentTask? = some t → t.exitWork = none)
    (notExec : ∀ t, mid.task? tid = some t → t.phase ≠ .exec) :
    Facts {committed with current := sel} child := by
  cases rec with
  | returns id t v selected row =>
    cases active.symm.trans selected
    have alive : t.exitWork = none := live t (by
      unfold KernelData.currentTask?
      change mid.current.bind mid.task? = _
      rw [selected]
      exact row)
    unfold Resume.returnedTask
    split <;> apply offcurrent_phase (restartBlock := _) old row off
      (RetryPhase.of_live old row (notExec t row) alive)
      (by first | apply RetryPhase.parked | apply RetryPhase.interrupted)

theorem reblock {c mid : Context} {out sel tid reason child}
    (old : Facts {c.kernel with current := sel} child) (off : sel ≠ some tid)
    (active : c.kernel.current = some tid)
    (valid : c.kernel.taskWaitValid reason = true) (gate : GateWait reason)
    (ran : (block reason).run c = .ok (out, mid)) :
    out = .blocked ∧ Facts {mid.kernel with current := sel} child ∧ mid.kernel.current = some tid := by
  obtain ⟨rfl, id, t, e, selected, hit, phase, kernel⟩ := Contracts.Attempt.block_run_frame ran
  cases active.symm.trans selected
  rw [kernel]
  exact ⟨rfl, offcurrent_phase old hit off (phase ▸ .calling e) (.blocked e reason valid gate), active⟩

end ProvableZdr.Gate.Proof.Procs.Retry
namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Check one recorded retry in the kernel after any stack growth. The blocked
task survives growth, so each handler can use its original entry and wait. -/
theorem of_trace {k : KernelData} {tid task entry wait answers cpu r child}
    (old : Facts k child) (noKvm : VM.NoKvm k) (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (found : k.task? tid = some task)
    (blocked : task.phase = .blocked entry wait)
    (check : ∀ {g u : KernelData}, Facts g child → VM.NoKvm g → Files.DeliveryReady g →
      OnlyVsockSockets g → g.task? tid = some task → g.current ≠ some tid →
      g.pendingExecs = k.pendingExecs → Resume.RetryTrace g u tid task entry wait → Facts u child ∧ VM.NoKvm u)
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply resume_of_step (P := fun g => Facts g child ∧ VM.NoKvm g ∧ Files.DeliveryReady g ∧
    OnlyVsockSockets g ∧ g.task? tid = some task ∧ g.pendingExecs = k.pendingExecs) ⟨old, noKvm, ready, sockets, found, rfl⟩ _ _ ran
  · rintro g id addr count perm kind ⟨prior, free, safe, vsock, row, execs⟩
    refine ⟨prior.grow id addr count perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨⟨free.files, free.vms⟩, ⟨safe.root, safe.init, safe.actions⟩, vsock, row, execs⟩
  · rintro ctx last v ⟨prior, free, safe, vsock, row, execs⟩ step
    obtain ⟨owner, saved, reason, ownerRow, phase, off, _, trace⟩ :=
      Resume.resumeStep_trace safe vsock (prior.waits tid) step
    cases Option.some.inj (row.symm.trans ownerRow)
    cases phase.symm.trans blocked
    exact check prior free safe vsock row off execs trace

end ProvableZdr.Gate.Proof.Procs.Retry
