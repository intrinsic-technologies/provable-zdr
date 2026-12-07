import ProvableZdr.Gate.Contracts.Sink.Sleep
import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.MachineProcsGrowth
import ProvableZdr.Gate.Proof.MachineProcsSleep
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls TwoProcessFrame Transfers

/-- Lift the process facts from a wait's retry through any stack-growth retries
and the final driver release in a kernel with no KVM objects. -/
theorem resume_of_step {k : KernelData} {tid : Tid} {answers cpu r child} {P : KernelData → Prop}
    (start : P k)
    (growth : ∀ g id address count perm kind, P g → P (StackGrowth.grow g id address count perm kind))
    (retry : ∀ {ctx last v}, P ctx.kernel → (resumeStep tid).run ctx = .ok (v, last) →
      Facts last.kernel child ∧ VM.NoKvm last.kernel)
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  apply Installs.retry_fields (P := P) (Q := fun g => Facts g child) growth _ start body
  intro ctx last v holds action
  unfold withDriverReleaseOnCompletion at action
  have tail := run_get_bind action
  split at tail
  rotate_left
  · cases tail
  obtain ⟨value, mid, step, tail⟩ := run_bind_ok tail
  obtain ⟨facts, noKvm⟩ := retry holds step
  have tail := run_get_bind tail
  split at tail
  · obtain ⟨_, after, release, rest⟩ := run_bind_ok tail
    cases rest
    change Kvm.releaseUnheld _ mid = .ok (_, _) at release
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ noKvm.allKvmReferenced] at release
    cases release
    exact facts
  · cases tail
    exact facts

/-- A pause needs no reply answers. In any syscall context it either rejects
the retry or leaves an interrupted entry on its owner. -/
private theorem pause_step {ctx : Context} {tid task entry}
    (found : ctx.kernel.task? tid = some task) (blocked : task.phase = .blocked entry .pause)
    (off : ctx.kernel.current ≠ some tid) :
    (resumeStep tid).run ctx = if task.signalPending then
      .ok (0, {ctx with kernel := afterSleepInterrupt ctx.kernel tid task entry}) else .error (.input .invalid) := by
  have restart : Errno.restartCode? Errno.ERESTARTNOHAND.result = some .ERESTARTNOHAND := by decide
  have different : Errno.ERESTARTNOHAND.result ≠ Errno.ERESTART_RESTARTBLOCK.result := by decide
  cases signal : task.signalPending <;>
    simp [resumeStep, found, blocked, off, signal, different, waitOperations,
      setKernel, getCurrentTask, getCurrent, KernelData.currentTask?, task?_setTask,
      modifyCurrentTask, modifyKernel, restart, setReleased_eq,
      KernelData.releaseOutputs_of_sockets, Wait.releaseOrder, Wait.references, List.foldlM_nil,
      pure, StateT.pure, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, Except.bind,
      Except.pure, afterSleepInterrupt, sleepCaller] <;> try rfl

theorem resume_pause {k : KernelData} {tid t entry answers cpu r child}
    (old : Facts k child) (noKvm : VM.NoKvm k)
    (found : k.task? tid = some t) (blocked : t.phase = .blocked entry .pause)
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply resume_of_step (P := fun g => Facts g child ∧ VM.NoKvm g ∧ g.task? tid = some t)
    ⟨old, noKvm, found⟩ _ _ ran
  · intro g id addr count perm kind prior
    refine ⟨prior.1.grow id addr count perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨⟨prior.2.1.files, prior.2.1.vms⟩, prior.2.2⟩
  · intro ctx last value prior step
    have off := blocked_off_current prior.1.tasks prior.2.2 blocked
    rw [pause_step prior.2.2 blocked off] at step
    split at step
    · cases step
      exact ⟨pause_interrupt_rows prior.1 prior.2.2 blocked off, ⟨prior.2.1.files, prior.2.1.vms⟩⟩
    · contradiction

/-- On a sleep return the recorder updates the sleeping task and restores the
old selection. Sleep holds no open descriptions to release. -/
private theorem sleep_record {k u committed : KernelData} {tid task entry timer value es}
    (record : Resume.Recorded (.sleep timer) entry (Resume.started k tid task entry) (.returns value) committed)
    (released : (let final := {committed with current := Resume.restoredSelection k committed (.returns value)}
      final.releaseOpenFilesChecked ((Wait.sleep timer).releaseOrder final.openFileHeld)) = .ok (u, es)) :
    u = {(Resume.started k tid task entry).setTask tid
      (Resume.returnedTask {task with phase := .syscall entry} entry (.sleep timer) value) with
      current := k.current} := by
  cases record with
  | returns id cur _ selected found =>
    obtain rfl : tid = id := Option.some.inj selected
    have row : (Resume.started k tid task entry).task? tid =
        some {task with phase := .syscall entry} := by
      change (({k with current := some tid} : KernelData).setTask tid _).task? tid = _
      rw [task?_setTask, if_pos rfl]
    cases Option.some.inj (row.symm.trans found)
    cases released
    rfl

private theorem sleep_interrupt {timer : Sleep} {ctx last : Context} {out}
    (ran : (Time.Nanosleep.interrupt timer).run ctx = .ok (out, last)) :
    ∃ v, out = .returns v ∧ MemoryFrame ctx.kernel last.kernel := by
  unfold Time.Nanosleep.interrupt at ran
  cases mode : timer.remainder with
  | none => rw [mode] at ran; cases ran; exact ⟨_, rfl, .refl _⟩
  | some addr =>
    rw [mode] at ran
    dsimp only at ran
    split at ran
    · obtain ⟨now, mid, reading, rest⟩ := run_bind_ok (a := Time.readTime timer.deadline.clock) ran
      obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel reading
      have observed : MemoryFrame ctx.kernel mid.kernel := kernel ▸ MemoryFrame.update _ _ _ rfl
      split at rest
      · cases rest; exact ⟨_, rfl, observed⟩
      · obtain ⟨ok, next, wrote, finish⟩ := run_bind_ok (a := writeUserBytes addr _) rest
        have copied := observed.trans (MemoryFrame.write wrote)
        cases ok <;> cases finish <;> exact ⟨_, rfl, copied⟩
    · cases ran; exact ⟨_, rfl, .refl _⟩

private theorem sleep_body {tid task entry timer body out} {ctx last : Context}
    (chosen : Resume.ChosenBody tid task entry (.sleep timer) body) (ran : body.run ctx = .ok (out, last)) :
    ∃ v, out = .returns v ∧ MemoryFrame ctx.kernel last.kernel := by
  cases chosen with
  | signal selected => cases selected
  | interrupt selected =>
    obtain rfl : Time.Nanosleep.interrupt timer = body := Option.some.inj selected
    exact sleep_interrupt ran
  | retry selected =>
    obtain rfl : Time.Nanosleep.resume timer = body := by injection selected
    obtain ⟨time, kernel⟩ := Contracts.Sink.sleep_resume_time ran
    exact ⟨0, (Contracts.Sink.sleep_resume_result ran).1, kernel ▸ MemoryFrame.update _ _ _ rfl⟩

private theorem sleep_record_facts {k u mid committed : KernelData} {tid task entry timer value es child}
    (old : Facts k child) (free : VM.NoKvm k) (found : k.task? tid = some task)
    (blocked : task.phase = .blocked entry (.sleep timer)) (off : k.current ≠ some tid)
    (changes : MemoryFrame (Resume.started k tid task entry) mid)
    (record : Resume.Recorded (.sleep timer) entry mid (.returns value) committed)
    (released : (let final := {committed with current := Resume.restoredSelection k committed (.returns value)}
      final.releaseOpenFilesChecked ((Wait.sleep timer).releaseOrder final.openFileHeld)) = .ok (u, es)) :
    Facts u child ∧ VM.NoKvm u := by
  cases changes with
  | update spaces backing time keys =>
    let base : KernelData := {k with spaces, backing, time}
    have frame : MemoryFrame k base := .update spaces backing time keys
    have target := sleep_record (k := base) (tid := tid) (task := task) (entry := entry) record released
    rw [target]
    refine ⟨sleep_record_rows (frame.holds old) found blocked off _ ?_, ⟨free.files, free.vms⟩⟩
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩

/-- An accepted sleep retry, including a relative sleep that writes the remaining time. -/
theorem resume_sleep {k : KernelData} {tid task entry timer answers cpu r child}
    (old : Facts k child) (noKvm : VM.NoKvm k) (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (found : k.task? tid = some task)
    (blocked : task.phase = .blocked entry (.sleep timer))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply resume_of_step (P := fun g => Facts g child ∧ VM.NoKvm g ∧ Files.DeliveryReady g ∧
    OnlyVsockSockets g ∧ g.task? tid = some task) ⟨old, noKvm, ready, sockets, found⟩ _ _ ran
  · rintro g id addr count perm kind ⟨prior, free, safe, vsock, row⟩
    refine ⟨prior.grow id addr count perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨⟨free.files, free.vms⟩, ⟨safe.root, safe.init, safe.actions⟩, vsock, row⟩
  · rintro ctx last v ⟨prior, free, safe, vsock, row⟩ step
    obtain ⟨owner, saved, wait, atOwner, reason, off, _, trace⟩ :=
      Resume.resumeStep_trace safe vsock (prior.waits tid) step
    cases Option.some.inj (row.symm.trans atOwner)
    cases reason.symm.trans blocked
    cases trace with
    | intro chosen source acted recorded released =>
      obtain ⟨value, rfl, changes⟩ := sleep_body chosen acted
      rw [source] at changes
      exact sleep_record_facts prior free row blocked off changes recorded released

end ProvableZdr.Gate.Proof.Procs
