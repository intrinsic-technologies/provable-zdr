import ProvableZdr.Gate.Proof.Sub.KfFields.LimitFrames
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk KernelFrame Procs Procs.ExitGroupCall

theorem Back.reaped {pid : ProcessId} (k : KernelData) (gone : ProcessId) : Back pid k (k.reapProcess gone) := by
  intro limits row
  by_cases same : gone = pid
  · subst gone
    simp [KernelData.reapProcess,KernelData.process?] at row
  · have kept : (k.reapProcess gone).process? pid = k.process? pid := by
      simp only [KernelData.reapProcess,KernelData.process?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase]
      split
      · exact (same (Std.LawfulEqCmp.eq_of_compare (by assumption))).elim
      · rfl
    rwa [kept] at row

theorem Back.retired {pid : ProcessId} (k : KernelData) (tid : Tid) (group : ProcessId) :
    Back pid k (VM.retireExitTask k tid group) := by
  have signal : Back pid k (k.retireSignalTarget group tid) := by
    unfold KernelData.retireSignalTarget
    split
    · exact Back.refl pid k
    · exact .stored (.modifyGroup _ _ _ (fun _ => rfl))
  have remember (m : KernelData) : Back pid m (m.rememberLeader group) := by
    unfold KernelData.rememberLeader
    split
    · exact .stored (.modifyGroup _ _ _ (fun _ => rfl))
    · exact Back.refl pid m
  unfold VM.retireExitTask
  split
  · exact signal.trans (remember _)
  · exact signal

private theorem stage {pid : ProcessId} {ctx last : Context} {tid task work clear out child}
    (s : Active child ctx.kernel) (selected : ctx.kernel.current = some tid)
    (owner : ctx.kernel.task? tid = some task) (ph : task.phase = .exiting work) (off : tid ≠ pid1)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : Back pid ctx.kernel last.kernel := by
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,mid,next,mem,eq⟩ := exit_cleanup_body s.handler.facts selected owner st ran
    rw [eq]
    cases mem
    exact .tables rfl
  | release => exact .tables (exit_release_body s.handler s.sockets selected owner ph st ran).2.2.2.2
  | notify =>
    obtain ⟨_,status,reported,_,frame,finished⟩ := exit_notify_exact s.handler.facts off selected owner st ran
    let retired := VM.retireExitTask ctx.kernel tid task.process
    let marked := retired.modifyProcess tid.toProcessId fun p =>
      {p with groupExit := some status, leaderExitStatus := some reported}
    have before : Back pid ctx.kernel marked := (Back.retired ctx.kernel tid task.process).trans
      (.stored (.modifyGroup retired tid.toProcessId _ (fun _ => rfl)))
    rcases frame.finish_choices s.handler.facts s.init s.quiet s.handler.ready.actions off finished with eq | eq
    · rw [eq]; exact before
    · rw [eq]; exact before.trans (.reaped _ _)

private theorem stages {pid : ProcessId} {ctx last : Context} {tid child due clear v}
    (start : State tid child {ctx.kernel with current := none}) (off : tid ≠ pid1)
    (ran : (Exit.runStages tid due clear).run ctx = .ok (v,last)) : State tid child {last.kernel with current := none} ∧
    Back pid ctx.kernel last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply loop_kept (I := fun k => State tid child {k with current := none} ∧
    Back pid ctx.kernel k) _ _ _ ⟨start,Back.refl pid ctx.kernel⟩ looped
  intro due _ c l v inv body
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work workAt
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      cases hit : c.kernel.task? tid with
      | none => rw [hit] at workAt; cases workAt
      | some t =>
        have phase : t.phase = .exiting work := by
          rw [hit] at workAt
          change t.exitWork = some work at workAt
          unfold Task.exitWork at workAt
          split at workAt <;> cases workAt
          assumption
        obtain ⟨state,backed⟩ := inv
        cases state with
        | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
        | active s =>
          have f := s.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := s.selection (some tid) f
          refine ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            rfl hit phase off advanced, backed.trans ?_⟩
          exact stage (ctx := {c with kernel := {c.kernel with current := some tid}}) selected rfl hit phase off advanced
    · cases body; exact inv
  · cases body; exact inv

private theorem group {pid : ProcessId} {ctx last : Context} {tid task status out child}
    (h : Active child ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    out = .exits ∧ Facts {last.kernel with current := none} child ∧
      Back pid ctx.kernel last.kernel := by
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
    have backing : Back pid ctx.kernel c4.kernel := by
      rw [Files.commit_group_eq] at committed
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at committed
      cases chosen : ctx.kernel.process? task.process with
      | none => rw [chosen] at committed; contradiction
      | some g =>
        rw [chosen] at committed
        cases committed
        exact (show Back pid ctx.kernel (VM.startGroupExitMembers ctx.kernel task.process g
          (.exited (status.setWidth 8).toNat) (ctx.kernel.threadsInOrder task.process)) from
          .stored (.groupExit ..))
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, _, set, finish⟩ := run_bind_ok ran
      cases set; cases finish
      exact ⟨rfl, same5 ▸ after.handler.facts, by rw [same5]; exact backing⟩
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : Active child {c.kernel with current := none})
          (backed : Back pid ctx.kernel c.kernel)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          o = .exits ∧ Facts {l.kernel with current := none} child ∧ Back pid ctx.kernel l.kernel := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨arrived,preserve⟩ := stages (pid := pid) (.active prior) off staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine ⟨rfl, loop_kept (I := fun k => Facts {k with current := none} child ∧ Back pid ctx.kernel k) _ _
          (fun x _ c l v inv step => ?_) ⟨arrived.facts, backed.trans preserve⟩ looped⟩
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) (same6 ▸ same5 ▸ backing)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

theorem exit_group (pid : ProcessId) {s : KernelState} {tid answers r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Back pid s.external r.kernel := by
  obtain ⟨child,old⟩ := mi.procs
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
    (P := fun k => Active child k ∧ (k.current = some tid ∧ k.task? tid = some call.task) ∧ Back pid s.external k)
    (Q := fun out k => out = .exits ∧ Facts {k with current := none} child ∧ Back pid s.external k)
    (fun k id addr n perm kind h => ⟨h.1.grow id addr n perm kind, (by
      unfold StackGrowth.grow; split <;> exact h.2.1), (by unfold StackGrowth.grow; split <;> exact h.2.2)⟩)
    (fun h one => by
      obtain ⟨exits, rest, backed⟩ := group (pid := pid) h.1 h.2.1.1 h.2.1.2 off one
      exact ⟨exits, rest, h.2.2.trans backed⟩) ⟨prior, ⟨current, found⟩, Back.refl pid s.external⟩ body
  obtain ⟨outcome, midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  rw [kernel, ← midEq]
  exact kept.2

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
