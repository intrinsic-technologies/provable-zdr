import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitStagesGrowth

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs KernelFrame

private theorem skipLoop {α : Type} (xs : List α) (f : α → PUnit → SysM (ForInStep PUnit))
    (skip : ∀ x v, f x v = pure (.yield ⟨⟩)) : Files.NoGrowth (forIn xs PUnit.unit f) := by
  induction xs with
  | nil => exact Files.NoGrowth.pure _
  | cons x xs ih => rw [List.forIn_cons,skip]; exact ih

/-- A reached exit_group can stage only its calling child. The staged exit loop
cannot request a parent stack page and the loop over other group members is empty. -/
theorem body {ctx : Context} {tid task child status start count rem}
    (active : ExitGroupCall.Active child ctx.kernel) (pk : PrefixData ctx.kernel)
    (hcur : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) : (Exit.group status).run ctx ≠ .error (.input (.grewStack 0 start count rem)) := by
  intro ran
  unfold Exit.group at ran
  rcases KWalk.run_bind_error ran with h1 | ⟨caller, c1, r1, ran⟩
  · unfold getCurrent at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
    split at h1 <;> cases h1
  obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
  obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
  rcases KWalk.run_bind_error ran with h2 | ⟨running, c2, r2, ran⟩
  · unfold getCurrentTask at h2; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h2
    split at h2 <;> cases h2
  obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
  obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
  rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rcases KWalk.run_bind_error ran with h3 | ⟨_, c3, r3, ran⟩
  · rw [Files.check_init_exit_eq] at h3
    cases hreq : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
    | error f =>
      simp only [hreq, liftRequire] at h3
      dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at h3
      unfold MissingFact.stop at h3; split at h3 <;> cases h3
    | ok _ => simp only [hreq, liftRequire] at h3; cases h3
  have eq3 : c3 = ctx := by
    rw [Files.check_init_exit_eq] at r3
    cases hreq : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
    | error f =>
      simp only [hreq, liftRequire] at r3
      dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at r3; cases r3
    | ok _ =>
      simp only [hreq, liftRequire] at r3
      exact (Prod.mk.inj (Except.ok.inj r3)).2.symm
  rw [eq3] at ran
  rcases KWalk.run_bind_error ran with h4 | ⟨members, c4, r4, ran⟩
  · exact ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec ProvableZdr.Gate.Proof.PrefixExitExec.commitGroup_no_grew) h4).elim
  have solo := (Files.commit_group_frame r4).1.trans (ExitGroupCall.members active.handler.facts.leaders found)
  have after := ExitGroupCall.commit active found off r4
  have apart : task.process ≠ .namespaceInit := fun eq => off
    (congrArg ProcessId.leaderTid ((active.handler.facts.leaders tid task found).symm.trans eq))
  have hav4 := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
    ProvableZdr.Gate.Proof.PrefixExitExec.commitGroup_avoid) (P := fun _ => True) active.handler.ready.init apart r4).1
  dsimp only at ran
  split at ran
  · rcases KWalk.run_bind_error ran with hu | ⟨_, _, hu, _⟩ <;> cases hu
  rcases KWalk.run_bind_error ran with h5 | ⟨yielded, c5, r5, ran⟩
  -- lean-x86: main has no `Exit.yieldRequested`; exit_group reads `Exit.YieldChoice`.
  · exact ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.quiet_yieldChoice) _ _ _ _ _ h5).elim
  have hsame5 := Walk.Reads.yieldChoice r5
  split at ran
  · rcases KWalk.run_bind_error ran with h6 | ⟨_, _, _, h7⟩
    · unfold modifyKernel at h6; simp only [StateT.run_modify] at h6; cases h6
    · cases h7
  · rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
    try dsimp only at ran
    rcases KWalk.run_bind_error ran with h6 | ⟨⟨lastVal, _⟩, c6, r6, ran⟩
    · exact ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
        ProvableZdr.Gate.Proof.PrefixExitExec.quiet_lastHolderChoice) _ _ _ _ _ _ _ h6).elim
    have hsame6 := (Walk.Reads.lastHolder _ _ r6).trans hsame5
    dsimp only at ran
    have hgo : (Exit.runStages tid [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (tid.val != lastVal)) >>=
        fun _ => (forIn c5.kernel.tasks.toList PUnit.unit fun x _ => do
          if (x.1 != tid && members.any (fun m => m.1 == x.1)) = true then
            Exit.runStages x.1 [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (x.1.val != lastVal))
          else pure PUnit.unit
          pure (ForInStep.yield PUnit.unit)) >>= fun _ => pure Outcome.exits).run c6 =
        .error (.input (.grewStack 0 start count rem)) := ran
    have pk6 : PrefixData c6.kernel := hsame6 ▸ hav4.prefixData pk
    rcases KWalk.run_bind_error hgo with failed | ⟨_,c7,_,tail⟩
    · exact stages _ off pk6 (.active (hsame6 ▸ after)) failed
    · rcases KWalk.run_bind_error tail with failed | ⟨_,_,_,done_⟩
      · apply skipLoop _ _ _ c7 0 start count rem failed
        intro x v
        have skip : (x.1 != tid && members.any (fun m => m.1 == x.1)) = false := by
          rw [solo]; by_cases eq : x.1 = tid <;> simp [eq,Ne.symm]
        simp [skip]
      · cases done_

end ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth
