import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.MachineProcsRun
import ProvableZdr.Gate.Contracts.Cleanup.Pause
import ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
import ProvableZdr.Gate.Proof.Machine.ForkRows

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem waits_attempt {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) : WaitsKept s.external u.external := by
  apply Files.attempt_relation WaitsKept WaitsKept.trans _ _ _ i task ran
  · intro s v tsc fault step
    obtain ⟨b, change⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s v tsc fault step).changes
    rcases change with eq | ⟨tid, t, trap, _, found, _, eq⟩ <;> rw [eq]
    · exact .same rfl
    · exact WaitsKept.trans (.same rfl) (.setTask found (fun _ _ blocked => by cases blocked))
  · intro k v tid trap repaired
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repaired
    exact WaitsKept.trans (.same (Procs.copyFilePage_tables copy).1)
      (.modifyTask _ _ _ (fun _ _ _ held => by cases held))
  · intro k v tid trap fails grown
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some grown
    exact WaitsKept.trans (.same (Procs.grow_tables _ _ _ _ _ _).1)
      (.modifyTask _ _ _ (fun _ _ _ held => by cases held))

/-- An instruction and all its retries can enter a syscall or stage a fatal exit.
Every blocked task in the successor was already on that exact wait. -/
theorem WaitsKept.run {s u : KernelState} {i es} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : WaitsKept s.external u.external := by
  rcases Files.run_relation_or_trapped WaitsKept waits_attempt
      (fun caller _ prior => prior.trans (.setTask (Option.get_mem caller.present)
        (fun _ _ held => by cases held))) step with kept | trapped
  · exact kept
  · obtain ⟨_, task, _, _, ref, _, _, ran, _, prior, edge⟩ := trapped
    obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    exact prior.trans (ScheduleRows.group_exit _ _ _ _ _).waits

theorem WaitsKept.network {s u : KernelState} {id event es}
    (step : Engine.step P s (.network id event) = .next u es) : WaitsKept s.external u.external := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  have eq := congrArg (fun z : KernelState => z.external.tasks) view
  exact .same eq

/-- Only the first transition to a send wait needs its handler identified.
A reblocked send may have a different iterator, but it carries the same entry. -/
theorem SendWaitNumber.of_phase_frame {k u : KernelData} (old : SendWaitNumber k)
    (frame : Pid1Kept k u)
    (introduced : ∀ prior entry it, k.task? pid1 = some prior →
      (prior.phase = .syscall entry ∨ ∃ w, prior.phase = .blocked entry w ∧
        ∀ prev, w ≠ .socket (.vsock (.send prev))) →
      WaitingAt u pid1 entry (.socket (.vsock (.send it))) →
      (Engine.syscallNumber entry.context).toNat = 1) : SendWaitNumber u := by
  rintro e it row
  obtain ⟨t, found, send⟩ := row
  obtain ⟨prior, was, kept⟩ := frame t found
  rw [send] at kept
  rcases kept with ⟨w, waited⟩ | ⟨pending, _⟩
  · by_cases previous : ∃ it', w = .socket (.vsock (.send it'))
    · obtain ⟨it', rfl⟩ := previous
      exact old e it' ⟨prior, was, waited⟩
    · exact introduced prior e it was (.inr ⟨w, waited, fun it' eq => previous ⟨it', eq⟩⟩)
        ⟨t, found, send⟩
  · exact introduced prior e it was (.inl pending) ⟨t, found, send⟩

/-- Fork only creates a row for the child. A parent send wait in the completed
reply comes from its unchanged row in the handler. -/
theorem SendWaitNumber.fork {s u : KernelState} {tid answers r es}
    (old : SendWaitNumber s.external) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (step : Engine.completeSyscall P s tid r = .next u es) : SendWaitNumber u.external := by
  obtain ⟨frame, v, out⟩ := ForkRows.pending mi call number ran
  have ready := frame.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have kept := ScheduleRows.complete ready (by rw [out]; exact fun _ _ => nofun) step
  apply SendWaitNumber.of_kept _ kept.waits
  rintro e it ⟨t, got, blocked⟩
  -- PID 1's row is kept up to the flag the fork clears, so its phase is kept.
  obtain ⟨t0, was, same⟩ := frame.pid1_of got
  exact old e it ⟨t0, was, (congrArg Task.phase same).symm.trans blocked⟩

/-- A returning PID-1 syscall must still be pending in the handler's kernel.
The following signal delivery can only preserve or discard a prior wait. -/
theorem SendWaitNumber.returns {s u : KernelState} {r : Syscalls.Result} {value es}
    (ready : Files.DeliveryReady r.kernel) (returned : r.outcome = .returns value)
    (step : Engine.completeSyscall P s pid1 r = .next u es) : SendWaitNumber u.external := by
  have frame := ScheduleRows.complete ready (by rw [returned]; exact fun _ _ => nofun) step
  apply SendWaitNumber.of_kept _ frame.waits
  rintro e it ⟨task, found, blocked⟩
  simp only [Engine.completeSyscall, returned, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step
  · exact absurd step ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases pending : r.kernel.pendingSyscall? pid1 with
  | none => simp [pending] at step
  | some call =>
    obtain ⟨_, lookup, phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (lookup.symm.trans found)
    rw [phase] at blocked
    contradiction

/-- The exits outcome is accepted only if the caller is gone or already has exit work. -/
theorem SendWaitNumber.exits {s u : KernelState} {r : Syscalls.Result} {es}
    (out : r.outcome = .exits) (step : Engine.completeSyscall P s pid1 r = .next u es) :
    SendWaitNumber u.external := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i accepted
  cases step
  rintro e it ⟨task, found, blocked⟩
  simp [found, Task.exitWork, blocked] at accepted

/-- Every wait installed by PID 1's scalar write carries the very same entry,
even if a partial send consumes credit before installing the wait. -/
theorem SendWaitNumber.write {s u : KernelState} {r : Syscalls.Result} {es}
    (call : KernelData.PendingSyscall s.external pid1)
    (number : (Engine.syscallNumber call.entry.context).toNat = 1)
    (handled : Handled s r) (step : Engine.completeSyscall P s pid1 r = .next u es) :
    SendWaitNumber u.external := by
  obtain ⟨kept, ready, noRestore⟩ := handled
  apply SendWaitNumber.of_kept _ (ScheduleRows.complete ready noRestore step).waits
  rintro e it ⟨task, found, blocked⟩
  obtain ⟨prior, lookup, frame⟩ := kept.saved _ found
  obtain ⟨_, was, pending⟩ := pendingSyscall_lookup call
  cases Option.some.inj (was.symm.trans lookup)
  have origin := Carries.of_kept frame (entry := e) (.inr (.inl ⟨_, blocked⟩))
  rcases origin with eq | ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [pending] at eq <;> cases eq
  exact number

theorem SendWaitNumber.pause {s u : KernelState} {answers es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 34)
    (step : Engine.step P s (.reply answers) = .next u es) : SendWaitNumber u.external := by
  have pause := Cleanup.pid1_pause_reply_frame mi.pid1.pid1Quiet pending number
    (mi.pid1.pid1Process.seccomp call) answers
  cases answers with
  | cons a rest => rw [pause] at step; contradiction
  | nil =>
    obtain ⟨_, parent, edge, _, was, phase, _⟩ := pause
    cases (Step.Result.next.inj (edge.symm.trans step)).1
    rintro e it ⟨task, found, send⟩
    cases Option.some.inj (was.symm.trans found)
    rw [phase] at send
    cases send

end ProvableZdr.Gate.Proof.Coverage
