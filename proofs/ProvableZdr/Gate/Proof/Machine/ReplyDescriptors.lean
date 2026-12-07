import ProvableZdr.Gate.Contracts.Wire.WriteFirstReply
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The fork instruction is not a return address of any measured syscall. -/
private theorem fork_not_continuation : CallSetup.savedContinuation 0x400214 = false := by decide +kernel

/-- A reply can expose live user code for PID 1 only by returning from a measured syscall.
Hence it cannot expose the fork instruction itself. -/
theorem ForkPipeStatuses.reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : ForkPipeStatuses u := by
  intro selected pc _
  exfalso
  have completed {tid r} (current : s.external.current = some tid) (handled : Coverage.Handled s r)
      (normal : tid = pid1 → ∀ e sp, r.outcome ≠ .executes e sp)
      (done : Engine.completeSyscall P s tid r = .next u es) : False := by
    have kept := Coverage.Kept.complete handled.2.1 handled.2.2 done
    have tidEq : tid = pid1 := Option.some.inj
      (current.symm.trans ((handled.1.trans kept).selected selected.1))
    subst tid
    obtain ⟨t, entry, v, found, phase, rip, _⟩ :=
      Coverage.complete_live handled.2.1 handled.2.2 (normal rfl) done selected
    obtain ⟨prev, was, carried⟩ := handled.1.saved t found
    have saved := Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 prev was)
      ((show Coverage.Carries t.phase entry from .inl phase).of_kept carried)
    have listed := saved.continuation
    have ret : u.RIP = entry.returnPoint.rip := rip
    rw [← ret, pc] at listed
    exact Bool.noConfusion (listed.symm.trans fork_not_continuation)
  rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, branch⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases branch with ⟨call, r, pending, ran, done⟩ | ⟨task, work, r, found, phase, ran, done⟩ |
      ⟨task, r, found, phase, ran, done⟩ | ⟨task, ctx, addr, r, found, phase, ran, delivered⟩
    · obtain ⟨handled, normal⟩ := Pid1Phase.handler_kept inv mi pending ran
      exact completed current handled normal done
    · obtain ⟨handled, normal⟩ := Pid1Phase.exit_kept inv mi current found phase ran
      exact completed current handled normal done
    · exact ChildCases.noExecPhase mi found phase
    · obtain ⟨kept, _⟩ := Pid1Phase.start_kept inv mi current found phase ran
      obtain ⟨_, live⟩ := (Walk.run_action (Walk.cloneStart addr) ran).started tid
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      have before : r.kernel.current = some pid1 :=
        (Coverage.Kept.default_delivery (live ready) delivered).selected selected.1
      have eq := Option.some.inj (current.symm.trans (kept.selected before))
      subst tid
      have saved := mi.pid1Ctx.2 task found
      rw [phase] at saved
      exact saved

/-- A returning or departed parent has no pending or blocked write while the kernel is
finishing that outcome. -/
private theorem writes_of_no_call {s : KernelState}
    (clear : ∀ t e, s.external.task? pid1 = some t → Coverage.Carries t.phase e → False) :
    Pid1OutstandingWrite s := by
  constructor
  · rintro e _ ⟨t, found, ph, _, _⟩
    exact (clear t e found (.inl ph)).elim
  · rintro e ⟨t, w, _, found, ph, _, _⟩
    exact (clear t e found (.inr (.inl ⟨w, ph⟩))).elim

theorem Pid1OutstandingWrite.parent_return {s u es v} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .returns v)
    (step : Engine.completeSyscall P s pid1 r = .next u es) : Pid1OutstandingWrite u := by
  apply writes_of_no_call
  intro t e found carried
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  -- `completeSyscall`: a returned restart code is one of two gaps.
  split at step
  · exact absurd step LinuxLemmas.gap_ite_ne_next
  cases pending : r.kernel.pendingSyscall? pid1 with
  | none => simp [pending] at step
  | some c =>
    simp only [pending] at step
    have live := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
      ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) ready c (Engine.returnFromSyscall c.entry v)
    obtain ⟨prev, was, kept⟩ := (Coverage.Kept.default_delivery live step).saved t found
    change (r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1 = some prev at was
    rw [task?_setTask] at was
    simp only [ite_true, Option.some.injEq] at was
    subst prev
    rcases carried.of_kept kept with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem Pid1OutstandingWrite.parent_exit {s u es} {r : Syscalls.Result} (out : r.outcome = .exits)
    (step : Engine.completeSyscall P s pid1 r = .next u es) : Pid1OutstandingWrite u := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i accepted
  cases step
  apply writes_of_no_call
  intro t e found carried
  rcases carried with ph | ⟨_, ph⟩ | ⟨_, ph⟩ <;> simp [found, Task.exitWork, ph] at accepted

/-- Handling a different syscall for PID 1 cannot leave it waiting for a write. -/
theorem Pid1OutstandingWrite.parent_nonwrite {h s w u es answers}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (other : Engine.syscallNumber call.entry.context ≠ 1)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1OutstandingWrite u := by
  have noWrite {t e} (found : u.external.task? pid1 = some t) (saved : Coverage.Carries t.phase e)
      (number : Engine.syscallNumber e.context = 1) : False := by
    obtain ⟨b, was, kept | ⟨_, parked⟩⟩ := (Pid1Phase.reply inv mi step).task t found
    · obtain ⟨_, row, ph⟩ := pendingSyscall_lookup call
      cases Option.some.inj (row.symm.trans was)
      rcases saved.of_kept kept with eq | ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [ph] at eq <;> cases eq
      exact other number
    · rw [parked] at saved
      rcases saved with eq | ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq
  constructor
  · rintro e _ ⟨t, found, ph, nr, _⟩
    exact (noWrite found (.inl ph) nr).elim
  · rintro e ⟨t, wait, _, found, ph, nr, _⟩
    exact (noWrite found (.inr (.inl ⟨wait, ph⟩)) nr).elim

/-- No accepted reply leaves an ioctl pending on the selected parent. -/
theorem Pid1NsmIoctlCore.reply {h s w u es answers n}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1NsmIoctlCore u n := by
  intro call
  obtain ⟨selected, found, phase⟩ := pendingSyscall_lookup call
  have waiting : Contracts.Wire.SelectedPending u.external pid1 call.entry :=
    ⟨selected, call.task, found, phase⟩
  exfalso
  rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, branch⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases branch with ⟨ref, r, pending, ran, done⟩ | ⟨t, work, r, row, ph, ran, done⟩ |
      ⟨t, r, row, ph, ran, done⟩ | ⟨t, ctx, addr, result, row, ph, ran, delivered⟩
    · obtain ⟨handled, _⟩ := Pid1Phase.handler_kept inv mi pending ran
      exact Contracts.Wire.complete_clears_selected_pending handled.2.1 handled.2.2 done waiting
    · obtain ⟨handled, _⟩ := Pid1Phase.exit_kept inv mi current row ph ran
      exact Contracts.Wire.complete_clears_selected_pending handled.2.1 handled.2.2 done waiting
    · exact ChildCases.noExecPhase mi row ph
    · obtain ⟨rows, live⟩ := (Walk.run_action (Walk.cloneStart addr) ran).started tid
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      obtain ⟨cpu, prior, was, oldPhase⟩ := Contracts.Wire.pending_before_frame
        (ChildKept.default_delivery (live ready) delivered) waiting
      obtain ⟨b, before, _, _, priorCall, _⟩ := rows.tasks pid1 prior was
      obtain ⟨pending, chosen⟩ := priorCall call.entry oldPhase
      cases Option.some.inj (current.symm.trans (chosen cpu))
      cases Option.some.inj (row.symm.trans before)
      rw [ph] at pending
      cases pending

end ProvableZdr.Gate.Proof
