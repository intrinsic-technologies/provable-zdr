import ProvableZdr.Gate.Proof.Machine.ChildExit
import ProvableZdr.Gate.Proof.Machine.ProcessReply

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A blocking syscall saves its entry and hands the CPU back to the scheduler.
The wait must satisfy the kernel's resource check when installed. -/
theorem Facts.blocked {k : KernelData} {child tid task entry wait}
    (old : Facts k child) (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (valid : k.taskWaitValid wait = true) (gate : GateWait wait) :
    Facts ({k.setTask tid {task with phase := .blocked entry wait} with current := none} : KernelData) child := by
  let g := {k with current := none}
  let next := {task with phase := Task.Phase.blocked entry wait}
  let u := g.setTask tid next
  change Facts u child
  have prior : Facts g child := old.idle
  have was : g.task? tid = some task := found
  have exec (q : Tid) : (u.task? q).any (·.phase == .exec) = (g.task? q).any (·.phase == .exec) :=
    lookup_set was q (fun t => t.any (·.phase == .exec)) (by simp [next, phase]; rfl)
  refine ⟨set_existing prior.domain was next, ?_, (phase_groups was _).trans prior.groups,
    (fun call => nomatch call.selected), prior.parents.of_processes rfl,
    leaders_set prior.leaders (show next.process = tid.toProcessId from prior.leaders tid task was),
    prior.noNotification, prior.initParent.of_processes rfl, prior.waits.setTask _ _ ?_⟩
  · apply Eq.trans _ prior.tasks
    unfold KernelData.tasksValid
    simp only [show u.current = none from rfl, show g.current = none from rfl, Option.all_none,
      show u.currentTask? = none from rfl, show g.currentTask? = none from rfl, Bool.true_and, exec]
    apply congrArg (fun b => _ && b)
    apply all_rows_set was next
    have good : u.taskWaitValid wait = true := (blockedWait_congr rfl wait : u.taskWaitValid wait =
      k.taskWaitValid wait).trans valid
    simp [next, phase, Task.holdsResources, Task.exitWork, good]
    rfl
  · intro e w reason
    change Task.Phase.blocked entry wait = .blocked e w at reason
    cases reason
    exact gate

/-- Both accepted blocked outcomes deschedule the caller. The ordinary wait
path also updates its rseq refresh flag. -/
theorem complete_blocked {s u : KernelState} {r : Syscalls.Result} {tid es child}
    (idle : Facts {r.kernel with current := none} child) (out : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done_
  split at done_ <;> try contradiction
  split at done_
  · cases done_; exact idle
  · split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    cases done_
    apply idle.modifyTask_view
    · intro t hit
      obtain ⟨_, flag⟩ := row_rseq idle.tasks hit
      simp only [rowView, Rseq.scheduleRefresh, flag]
      cases t.rseq <;> rfl
    · exact fun _ _ => .inr rfl

/-- The raw blocking operation supplies the affected TID and saved syscall entry. -/
theorem block_body {ctx last : Context} {child wait out}
    (old : Facts ctx.kernel child) (valid : ctx.kernel.taskWaitValid wait = true) (gate : GateWait wait)
    (ran : (block wait).run ctx = .ok (out, last)) :
    out = .blocked ∧ Facts {last.kernel with current := none} child := by
  obtain ⟨outcome, _, _, _, _, found, phase, kernel⟩ := Contracts.Attempt.block_run_frame ran
  exact ⟨outcome, kernel ▸ old.blocked found phase valid gate⟩

theorem pause_completed {s u : KernelState} {tid raw answers r es child}
    (old : Facts s.external child)
    (ran : Syscalls.execute s.external 34 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  unfold Syscalls.execute at ran
  rw [show catalog.lookup 34 = some (fun _ => Pause.execute) from rfl] at ran
  obtain ⟨last, body, kernel⟩ := Walk.runOutcome_ok ran
  unfold withDriverReleaseOnReturn at body
  obtain ⟨out, mid, blocked, finish⟩ := run_bind_ok body
  obtain ⟨rfl, facts⟩ := block_body (wait := .pause) old rfl trivial blocked
  change Except.ok (Outcome.blocked, mid) = Except.ok (r.outcome, last) at finish
  obtain ⟨outcome, rfl⟩ := Prod.mk.inj (Except.ok.inj finish)
  exact complete_blocked (kernel ▸ facts) outcome.symm done_

end ProvableZdr.Gate.Proof.Procs
