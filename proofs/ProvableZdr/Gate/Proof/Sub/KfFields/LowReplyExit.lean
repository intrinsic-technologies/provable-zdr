import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyCalls
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit

namespace ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Cut.LowResume Walk

/-- Only the exiting task belongs to its group. Its own exit stages preserve
the parent's layout, and the loop over other group members has no work. -/
private theorem group_layout {status : BitVec 32} {ctx next : Context} {out tid task}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (hcur : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit)
    (solo : ctx.kernel.threadsInOrder task.process = [(tid, task)])
    (ran : (Exit.group status).run ctx = .ok (out, next)) :
    Space0Layout ctx.kernel next.kernel := by
  unfold Exit.group at ran
  obtain ⟨caller, c1, r1, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
  obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
  obtain ⟨running, c2, r2, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
  obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran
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
  obtain ⟨members, c4, r4, ran⟩ := run_bind_ok ran
  obtain ⟨hmemEq, departed⟩ := Departs.commitGroup r4
  obtain ⟨kept, spaces, _⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
    ProvableZdr.Gate.Proof.PrefixExitExec.commitGroup_avoid) (P := NoBytes) ready.init hnotInit r4
  have layout : Space0Layout ctx.kernel c4.kernel := .of_sameSpace0 (by simp only [KernelData.space?, spaces])
  have ran := Walk.run_unless ran
  obtain ⟨yielded, c5, r5, ran⟩ := run_bind_ok ran
  -- lean-x86: the yield and the last holder are read by choice readers
  -- (as in Fields.MasksReplyExitGroup).
  have hsame5 := Walk.Reads.yieldChoice r5
  split at ran
  · obtain ⟨_, c6, r6, ran⟩ := run_bind_ok ran; cases r6; cases ran
    exact hsame5 ▸ layout
  · have ran := Transfers.run_get_bind ran
    try dsimp only at ran
    obtain ⟨choice, c6, r6, ran⟩ := run_bind_ok ran
    have hsame6 := (Walk.Reads.lastHolder _ _ r6).trans hsame5
    obtain ⟨lastVal, admitted⟩ := choice
    try dsimp only at ran
    · have hgo : (Exit.runStages tid [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (tid.val != lastVal)) >>=
          fun _ => (forIn c5.kernel.tasks.toList PUnit.unit fun x _ => do
            if (x.1 != tid && members.any (fun m => m.1 == x.1)) = true then
              Exit.runStages x.1 [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (x.1.val != lastVal))
            else pure PUnit.unit
            pure (ForInStep.yield PUnit.unit)) >>= fun _ => pure Outcome.exits).run c6 = .ok (out, next) := ran
      have pk6 : PrefixData c6.kernel := hsame6 ▸ kept.prefixData pk
      have noninit : ∀ t, c6.kernel.task? tid = some t → t.process ≠ .namespaceInit := by
        intro t atRow
        rw [hsame6] at atRow
        obtain ⟨old, was, _, _, group, _⟩ := departed.tasks tid t atRow
        cases Option.some.inj (found.symm.trans was)
        exact group ▸ hnotInit
      obtain ⟨_, c7, staged, ran⟩ := run_bind_ok hgo
      obtain ⟨_, later, _⟩ := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
        ProvableZdr.Gate.Proof.PrefixExitExec.runStages_peer) (P := NoBytes) hne _ _ pk6 noninit).1 staged
      obtain ⟨_, c8, looped, tail⟩ := run_bind_ok ran
      cases tail
      apply loop_kept (I := Space0Layout ctx.kernel) _ _ _ (layout.trans (hsame6 ▸ later)) looped
      intro x _ c last v prior accepted
      have skip : (x.1 != tid && members.any (fun m => m.1 == x.1)) = false := by
        rw [hmemEq, solo]
        by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
      simp only [skip, Bool.false_eq_true, ↓reduceIte] at accepted
      cases accepted
      exact prior

theorem exitGroup {k raw answers cpu r tid task} (pk : PrefixData k) (floor : Floor0 k)
    (ready : Files.DeliveryReady k) (cur : k.current = some tid) (row : k.task? tid = some task)
    (off : tid ≠ pid1) (group : task.process ≠ .namespaceInit)
    (solo : k.threadsInOrder task.process = [(tid, task)])
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) rfl _ ran
  intro out last body
  let I (g : KernelData) := Files.DeliveryReady g ∧ g.current = some tid ∧
    g.task? tid = some task ∧ g.threadsInOrder task.process = [(tid, task)]
  refine growing (I := I) ?_ ?_ ?_ pk ⟨ready, cur, row, solo⟩ floor body
  · intro g id start count stack _ h _ _
    have quiet := Quiet.grow g ⟨id⟩ start count stack.permissions stack.kind
    exact ⟨(SideKept.grow g ..).ready h.1, quiet.current.trans h.2.1,
      by simpa only [KernelData.task?, quiet.tasks] using h.2.2.1,
      by simpa only [KernelData.threadsInOrder, quiet.tasks] using h.2.2.2⟩
  · intro c sp start count rem data h retry
    exact ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.exitGroupBody_peer) (P := NoBytes)
      data h.1 h.2.1 h.2.2.1 off group).2 retry
  · intro c next value data h lower accepted
    have post := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.exitGroupBody_peer) (P := NoBytes)
      data h.1 h.2.1 h.2.2.1 off group).1 accepted
    exact of_layout data (post.1.prefixData data) lower
      (group_layout data h.1 h.2.1 h.2.2.1 off group h.2.2.2 accepted)

theorem advanceExit {k work answers cpu r tid task} (pk : PrefixData k) (floor : Floor0 k)
    (cur : k.current = some tid) (row : k.task? tid = some task)
    (off : tid ≠ pid1) (group : task.process ≠ .namespaceInit)
    (done_ : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) : BodyResult r.kernel := by
  obtain ⟨last, body, eq⟩ := Walk.runOutcome_ok done_
  rw [eq]
  unfold Syscalls.advanceExit at body
  refine growing (I := fun g => g.current = some tid ∧ g.task? tid = some task) ?_ ?_ ?_
    pk ⟨cur, row⟩ floor body
  · intro g id start count stack _ h _ _
    have quiet := Quiet.grow g ⟨id⟩ start count stack.permissions stack.kind
    exact ⟨quiet.current.trans h.1, by simpa only [KernelData.task?, quiet.tasks] using h.2⟩
  · intro c sp start count rem data h retry
    exact (((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.exitAdvance_peer) (P := NoBytes) data h.1 h.2 off group).2 retry).1
  · intro c next value data h lower accepted
    obtain ⟨kept, layout, _⟩ := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.exitAdvance_peer) (P := NoBytes) data h.1 h.2 off group).1 accepted
    exact of_layout data (kept.prefixData data) lower layout

end ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
