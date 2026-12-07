import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit

namespace ProvableZdr.Gate.Proof.Procs.ExitGroupCall
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk KernelFrame

private theorem group {ctx last : Context} {tid task status out child}
    (h : Active child ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    out = .exits ∧ Facts {last.kernel with current := none} child ∧
      (AllEntriesBacked ctx.kernel → AllEntriesBacked last.kernel) := by
  unfold Exit.group at ran
  obtain ⟨caller, c1, getId, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent getId
  rw [eq1] at ran
  clear eq1 c1 getId
  obtain rfl : tid = caller := Option.some.inj (cur.symm.trans selected)
  obtain ⟨running, c2, getTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, hit⟩ := run_getCurrentTask getTask
  rw [eq2] at ran
  clear eq2 c2 getTask
  obtain rfl : task = running := by simpa [KernelData.currentTask?, cur, row] using hit
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok permitted =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨ids, c4, committed, ran⟩ := run_bind_ok ran
    have solo := (Files.commit_group_frame committed).1.trans (members h.handler.facts.leaders row)
    have after := commit h row off committed
    have backing : AllEntriesBacked ctx.kernel → AllEntriesBacked c4.kernel := by
      rw [Files.commit_group_eq] at committed
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at committed
      cases chosen : ctx.kernel.process? task.process with
      | none => rw [chosen] at committed; contradiction
      | some g =>
        rw [chosen] at committed
        cases committed
        let rows := ScheduleRows.group_exit ctx.kernel task.process g (.exited (status.setWidth 8).toNat) (ctx.kernel.threadsInOrder task.process)
        exact fun old => old.same rows.tables rows.opened
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, _, set, finish⟩ := run_bind_ok ran
      cases set; cases finish
      exact ⟨rfl, same5 ▸ after.handler.facts, same5 ▸ backing⟩
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : Active child {c.kernel with current := none})
          (backed : AllEntriesBacked ctx.kernel → AllEntriesBacked c.kernel)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          o = .exits ∧ Facts {l.kernel with current := none} child ∧ (AllEntriesBacked ctx.kernel → AllEntriesBacked l.kernel) := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨arrived,preserve⟩ := stages_with_descriptors (.active prior) off staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine ⟨rfl, loop_kept (I := fun k => Facts {k with current := none} child ∧ (AllEntriesBacked ctx.kernel → AllEntriesBacked k)) _ _
          (fun x _ c l v inv step => ?_) ⟨arrived.facts, fun b => preserve (backed b)⟩ looped⟩
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) (same6 ▸ same5 ▸ backing)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

/-- Both the staged and the synchronous handler return the exiting outcome. -/
theorem dispatch_with_descriptors {s : KernelState} {child tid answers r}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ∧ Facts {r.kernel with current := none} child ∧
      (AllEntriesBacked s.external → AllEntriesBacked r.kernel) := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  rw [number] at ran
  let raw := Engine.syscallArguments call.entry.context
  let op := ExitGroup.execute (raw.arg1.setWidth 32)
  have which : catalog.lookup 231 = some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last, accepted, kernel⟩ := runOutcome_ok ran
  unfold withDriverReleaseOnReturn at accepted
  obtain ⟨out, mid, body, tail⟩ := run_bind_ok accepted
  have prior : Active child s.external := .of_machine mi old
  obtain ⟨rfl, kept⟩ := retry_exit (body := op) (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩)
    (P := fun k => Active child k ∧ (k.current = some tid ∧ k.task? tid = some call.task) ∧ (AllEntriesBacked s.external → AllEntriesBacked k))
    (Q := fun out k => out = .exits ∧ Facts {k with current := none} child ∧ (AllEntriesBacked s.external → AllEntriesBacked k))
    (fun k id addr n perm kind h => ⟨h.1.grow id addr n perm kind, (by
      unfold StackGrowth.grow; split <;> exact h.2.1), fun b => (h.2.2 b).grow id addr n perm kind⟩)
    (fun h one => by
      obtain ⟨exits, rest, backed⟩ := group h.1 h.2.1.1 h.2.1.2 off one
      exact ⟨exits, rest, fun b => backed (h.2.2 b)⟩) ⟨prior, ⟨current, found⟩, id⟩ body
  obtain ⟨outcome, midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  exact ⟨outcome.symm, by rwa [kernel, ← midEq]⟩

theorem dispatchResult {s : KernelState} {child tid answers r}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ∧ Facts {r.kernel with current := none} child := by
  obtain ⟨exits, facts, _⟩ := dispatch_with_descriptors mi old call number ran
  exact ⟨exits,facts⟩

/-- The reached child has the only member row in its group. Both the yielded and the
synchronous exit preserve the process invariant when the engine accepts the reply. -/
theorem completed {s u : KernelState} {child tid answers r es}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  obtain ⟨outcome, kept⟩ := dispatchResult mi old call number ran
  obtain ⟨eq, _, idle⟩ := completeSyscall_exits outcome done_
  rw [eq] at idle ⊢
  simpa only [← idle] using kept

end ProvableZdr.Gate.Proof.Procs.ExitGroupCall
