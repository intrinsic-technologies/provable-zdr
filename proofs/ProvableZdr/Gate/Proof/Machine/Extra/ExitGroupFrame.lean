import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup

namespace ProvableZdr.Gate.Proof.Extra.ExitGroupFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls Procs Walk

/-- Exit stages temporarily select their owner. These predicates observe the
remaining kernel data at each iteration of the synchronous exit loop. -/
abbrev Idle (Q : KernelData → Prop) (k : KernelData) := Q {k with current := none}

def PreservesStage (Q : KernelData → Prop) : Prop :=
  ∀ {child : Option Tid} {c last : Context} {tid task work clear out},
    ExitGroupCall.Active child c.kernel → Idle Q c.kernel → tid ≠ pid1 →
    c.kernel.current = some tid → c.kernel.task? tid = some task → task.phase = .exiting work →
    (Exit.advance work clear).run c = .ok (out,last) → Idle Q last.kernel

def PreservesCommit (Q : KernelData → Prop) : Prop :=
  ∀ {child : Option Tid} {k : KernelData} {tid task}, ExitGroupCall.Active child k →
    Idle Q k → tid ≠ pid1 → k.task? tid = some task → ∀ p status,
      Idle Q (VM.startGroupExitMembers k task.process p status (k.threadsInOrder task.process))

private theorem stages {Q : KernelData → Prop} (stage : PreservesStage Q) {ctx last : Context} {tid child due clear v}
    (start : ExitGroupCall.State tid child {ctx.kernel with current := none}) (off : tid ≠ pid1)
    (held : Idle Q ctx.kernel) (ran : (Exit.runStages tid due clear).run ctx = .ok (v,last)) :
    ExitGroupCall.State tid child {last.kernel with current := none} ∧ Idle Q last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply loop_kept (I := fun k => ExitGroupCall.State tid child {k with current := none} ∧ Idle Q k) _ _ _ ⟨start,held⟩ looped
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
        obtain ⟨state,held⟩ := inv
        cases state with
        | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
        | active s =>
          have f := s.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := s.selection (some tid) f
          refine ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            rfl hit phase off advanced, ?_⟩
          exact stage (c := {c with kernel := {c.kernel with current := some tid}}) selected held off rfl hit phase advanced
    · cases body; exact inv
  · cases body; exact inv

/-- The commit callback receives the process row read by the syscall. -/
theorem groupWithLookup {Q : KernelData → Prop} (stage : PreservesStage Q)
    (commit : ∀ {child k tid task}, ExitGroupCall.Active child k → Idle Q k → tid ≠ pid1 →
      k.task? tid = some task → ∀ p status, k.process? task.process = some p →
      Idle Q (VM.startGroupExitMembers k task.process p status (k.threadsInOrder task.process))) {ctx last : Context} {tid task status out child}
    (h : ExitGroupCall.Active child ctx.kernel) (old : Idle Q ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    out = .exits ∧ Idle Q last.kernel := by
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
    have solo := (Files.commit_group_frame committed).1.trans (ExitGroupCall.members h.handler.facts.leaders row)
    have after := ExitGroupCall.commit h row off committed
    have rooted : Idle Q c4.kernel := by
      rw [Files.commit_group_eq] at committed
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at committed
      cases chosen : ctx.kernel.process? task.process with
      | none => rw [chosen] at committed; contradiction
      | some g =>
        rw [chosen] at committed
        cases committed
        exact commit h old off row g (.exited (status.setWidth 8).toNat) chosen
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, _, set, finish⟩ := run_bind_ok ran
      cases set; cases finish
      exact ⟨rfl, same5 ▸ rooted⟩
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : ExitGroupCall.Active child {c.kernel with current := none})
          (kept : Idle Q c.kernel)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          o = .exits ∧ Idle Q l.kernel := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨_,preserve⟩ := stages stage (.active prior) off kept staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine ⟨rfl, loop_kept (I := Idle Q) _ _
          (fun x _ c l v inv step => ?_) preserve looped⟩
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) (same6 ▸ same5 ▸ rooted)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

theorem group {Q : KernelData → Prop} (stage : PreservesStage Q) (commit : PreservesCommit Q) {ctx last : Context} {tid task status out child}
    (h : ExitGroupCall.Active child ctx.kernel) (old : Idle Q ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    out = .exits ∧ Idle Q last.kernel :=
  groupWithLookup stage (fun a prior child found p code _ => commit a prior child found p code)
    h old cur row off ran

end ProvableZdr.Gate.Proof.Extra.ExitGroupFrame
