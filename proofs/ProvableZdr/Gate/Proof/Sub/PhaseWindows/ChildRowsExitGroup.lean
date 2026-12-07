import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsExit
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps

/-!
# PID 1's exact phase across a child's `exit_group`

`ParentRaw.exit_group` (`Sub/KfFields/ParentRawExit.lean`) keeps PID 1's waits (`WaitBack`). Here
the same walk keeps PID 1's phase exactly: the commit starts the exit of the caller's own group
(its only thread, `members`), which leaves PID 1's row alone (`Census.phaseExact_beginThread`), and
each exit stage keeps the phase (`stage_exact`), with namespace init's empty signal table carried
by the `Departs` frame from the call's source (the `SurviveCalls` pattern).

`stages_exact` and `group_exact` are COPIES of the private `ParentRaw.stages` and
`ParentRaw.group` (`Sub/KfFields/ParentRawExit.lean`), with `WaitBack` replaced by `PhaseEq` and
a `Departs` frame from the source added.
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk KernelFrame Procs Procs.ExitGroupCall
open Sub.KfFields.ParentRaw (PhaseEq)

/-- Adapted from `ParentRaw.stages` (Sub/KfFields/ParentRawExit.lean:84-128): the exact phase and the
`Departs` frame from the source. -/
theorem stages_exact {s0 : KernelData} {task0 : Task} {ctx last : Context} {tid child due clear v}
    (lone : Lone s0 tid task0) (facts : Sub.MTruncate.Survive.ExitFacts s0)
    (start : State tid child {ctx.kernel with current := none}) (departs : Departs s0 ctx.kernel)
    (off : tid ≠ pid1) (ran : (Exit.runStages tid due clear).run ctx = .ok (v,last)) :
    State tid child {last.kernel with current := none} ∧ PhaseEq ctx.kernel last.kernel ∧
      Departs s0 last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply loop_kept (I := fun k => State tid child {k with current := none} ∧ PhaseEq ctx.kernel k ∧
    Departs s0 k) _ _ _ ⟨start, rfl, departs⟩ looped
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
        obtain ⟨state, backed, reach⟩ := inv
        cases state with
        | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
        | active s =>
          have f := s.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := s.selection (some tid) f
          have dsel : Departs s0 {c.kernel with current := some tid} :=
            reach.trans (Departs.select c.kernel tid lone.child (fun t' e f' ph => by
              obtain rfl := Option.some.inj (hit.symm.trans f')
              rw [phase] at ph
              cases ph))
          have ex := stage_exact (ctx := {c with kernel := {c.kernel with current := some tid}})
            selected rfl hit phase off (facts.departs dsel).empty advanced
          obtain ⟨⟨reached, _⟩, _⟩ := lone.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            dsel (fun id sock g => selected.sockets id sock g) rfl hit phase advanced
          exact ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            rfl hit phase off advanced, backed.trans (show PhaseEq c.kernel _ from ex), reached⟩
    · cases body; exact inv
  · cases body; exact inv

/-- Adapted from `ParentRaw.group` (Sub/KfFields/ParentRawExit.lean:130-186): the exact phase. -/
theorem group_exact {s0 : KernelData} {task0 : Task} {ctx last : Context} {tid task status out child}
    (lone : Lone s0 tid task0) (facts : Sub.MTruncate.Survive.ExitFacts s0) (departs : Departs s0 ctx.kernel)
    (h : Active child ctx.kernel) (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (off : tid ≠ pid1) (ran : (Exit.group status).run ctx = .ok (out,last)) :
    out = .exits ∧ Facts {last.kernel with current := none} child ∧ PhaseEq ctx.kernel last.kernel := by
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
    have reach4 : Departs s0 c4.kernel := departs.trans (Departs.commitGroup committed).2
    have backing : PhaseEq ctx.kernel c4.kernel := by
      rw [Files.commit_group_eq] at committed
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at committed
      cases chosen : ctx.kernel.process? task.process with
      | none => rw [chosen] at committed; contradiction
      | some g =>
        rw [chosen] at committed
        cases committed
        -- Adapted from the commit step of `Census.phaseExact_fatal_with_peer`
        -- (Census/IdleScrub.lean:150-170), with the members known to be the caller alone.
        have allOther : ∀ p ∈ ctx.kernel.threadsInOrder task.process, p.1 ≠ pid1 := by
          rw [members h.handler.facts.leaders row]
          intro p mem
          rw [List.mem_singleton] at mem
          rw [mem]
          exact off
        have fold (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData) (hxs : ∀ p ∈ xs, p.1 ≠ pid1) :
            Census.Pid1PhaseKeptExact m
              (xs.foldl (fun cur p => Syscalls.Exit.beginThread cur p.1 p.2 st false) m) := by
          induction xs generalizing m with
          | nil => exact Census.phaseExact_refl _
          | cons p tail ih =>
            exact Census.phaseExact_trans (Census.phaseExact_beginThread m p.1 p.2 st false (hxs p List.mem_cons_self))
              (ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
        have h0 : Census.Pid1PhaseKeptExact ctx.kernel
            {ctx.kernel with pendingExecs := ctx.kernel.pendingExecs.filter (fun id _ =>
              !(ctx.kernel.task? id).any (·.process == task.process))} := ⟨rfl, rfl, id⟩
        exact (Census.phaseExact_trans (Census.phaseExact_trans h0 (Census.phaseExact_modifyProcess _ _ _))
          (fold _ _ _ allOther)).1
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
          (backed : PhaseEq ctx.kernel c.kernel) (reach : Departs s0 c.kernel)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          o = .exits ∧ Facts {l.kernel with current := none} child ∧ PhaseEq ctx.kernel l.kernel := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨arrived, preserve, _⟩ := stages_exact lone facts (.active prior) reach off staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine ⟨rfl, loop_kept (I := fun k => Facts {k with current := none} child ∧ PhaseEq ctx.kernel k) _ _
          (fun x _ c l v inv step => ?_) ⟨arrived.facts, backed.trans preserve⟩ looped⟩
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) (same6 ▸ same5 ▸ backing) (same6 ▸ same5 ▸ reach4)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

/-- A child's `exit_group` keeps PID 1's phase exactly. -/
theorem exit_group_exact {h w} {s : KernelState} {tid answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (empty : Sub.MTruncate.Survive.InitActionsEmpty s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    PhaseEq s.external r.kernel := by
  obtain ⟨child,old⟩ := mi.procs
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have lone := ChildCases.loneChild inv mi found off
  have facts : Sub.MTruncate.Survive.ExitFacts s.external :=
    ⟨old.parents, old.initParent, init_process (Files.DeliveryReady.of_process mi.pid1.pid1Process
      mi.defaultActions), empty⟩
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
    (P := fun k => Active child k ∧ (k.current = some tid ∧ k.task? tid = some call.task) ∧
      PhaseEq s.external k ∧ Departs s.external k)
    (Q := fun out k => out = .exits ∧ Facts {k with current := none} child ∧ PhaseEq s.external k)
    (fun k id addr n perm kind h => ⟨h.1.grow id addr n perm kind, (by
      unfold StackGrowth.grow; split <;> exact h.2.1), h.2.2.1.trans (PhaseEq.grow (show PhaseEq k k from rfl) ..),
      h.2.2.2.trans (Departs.of_quiet (Quiet.grow k id addr n perm kind))⟩)
    (fun h one => by
      obtain ⟨exits, rest, backed⟩ := group_exact lone facts h.2.2.2 h.1 h.2.1.1 h.2.1.2 off one
      exact ⟨exits, rest, h.2.2.1.trans backed⟩)
    ⟨prior, ⟨current, found⟩, (show PhaseEq s.external s.external from rfl), .refl _⟩ body
  obtain ⟨outcome, midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  rw [kernel, ← midEq]
  exact kept.2

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
