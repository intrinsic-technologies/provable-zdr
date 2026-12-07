import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitReply
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame
import ProvableZdr.Gate.Proof.Machine.ProcessExitNotify
import ProvableZdr.Gate.Proof.Machine.ProcessExitCleanup
import ProvableZdr.Gate.Proof.Machine.ProcessExitRelease
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.PhaseFrame

/-!
# The rows after the engine's `exit_group`

`exitGroupRows` proves `ExitGroupRows`. The commit of `exit_group` puts every member of the
caller's group in exit work, and each exit stage keeps a task in exit work or retires it
(`Exiting`). The commit's status is the caller's `.exited` one, so the reply delivers no kill:
`exit_group_rk` (the step keeps the kill fields and reports no SIGKILL death of a live
child).

`ExitGroupFrame.group` keeps a predicate that holds before the commit, so it cannot show that the
caller has left its call. `groupExiting` repeats its walk with `Exiting` from the commit on.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
namespace ExitRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs Walk
open Extra.ExitGroupFrame Sub.ChildExecPath

/-- The task `tid` is absent or in exit work. -/
def Exiting (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → t.exitWork ≠ none

/-- Copy of the private `member_dead` (`Sub.KfFields.TaskPhases`). -/
theorem member_dead {k : KernelData} {id : Tid} {t : Task} {status}
    (live : t.exitWork = none) :
    ∀ v, (Exit.beginThread k id t status false).task? id = some v → v.exitWork ≠ none := by
  intro v hit
  simp only [Exit.beginThread, live, Option.isSome_none, Bool.false_eq_true, ite_false, Id.run] at hit
  repeat' split at hit
  all_goals
    change (_root_.LinuxUser.KernelData.modifyTask _ id _).task? id = some v at hit
    rw [Procs.task?_modifyTask, ite_eq_left rfl] at hit
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hit
    intro h; cases h

/-- Copy of the private `group_dead` (`Sub.KfFields.TaskPhases`): after the commit every
member of the group is in exit work. -/
theorem group_dead {k : KernelData} {id t proc} (status : ExitStatus)
    (found : k.task? id = some t) :
    Exiting id (VM.startGroupExitMembers k t.process proc status (k.threadsInOrder t.process)) := by
  have foldFrame (xs : List (Tid × Task)) (u : KernelData) :
      PhaseFrame u (xs.foldl (fun v (i,b) => Exit.beginThread v i b (proc.groupExit.getD status) false) u) := by
    induction xs generalizing u with
    | nil => exact .tables rfl
    | cons x xs ih => exact (PhaseFrame.beginThread u x.1 x.2 _).trans (ih _)
  have listed : (id, t) ∈ k.threadsInOrder t.process := by
    apply List.mem_mergeSort.mpr
    exact List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, by simp⟩
  cases work : t.exitWork with
  | some w =>
    intro v hit alive
    obtain ⟨a, row, phase⟩ := PhaseFrame.groupExit _ _ _ _ _ id v hit alive
    cases Option.some.inj (found.symm.trans row)
    have has : t.exitWork = none := by simpa only [Task.exitWork, phase] using alive
    cases work.symm.trans has
  | none =>
    obtain ⟨pre, post, eq⟩ := List.append_of_mem listed
    unfold VM.startGroupExitMembers
    dsimp only
    rw [eq, List.foldl_append, List.foldl_cons]
    intro v hit alive
    obtain ⟨a, row, phase⟩ := foldFrame post _ id v hit alive
    exact member_dead work a row (by simpa only [Task.exitWork, ← phase] using alive)

/-- Reaping a process rewrites only blocked child waits. -/
theorem Exiting.reap {tid : Tid} {k : KernelData} (old : Exiting tid k) (pid : ProcessId) :
    Exiting tid (k.reapProcess pid) := by
  intro t row
  change (k.reapProcess pid).tasks[tid]? = some t at row
  simp only [KernelData.reapProcess, Std.TreeMap.getElem?_map] at row
  obtain ⟨b, hit, eq⟩ := Option.map_eq_some_iff.mp row
  have exiting := old b hit
  split at eq
  · rename_i entry wait phase
    simp [Task.exitWork, phase] at exiting
  · cases eq; exact exiting

/-- Each exit stage keeps a task in exit work or retires it. -/
theorem stageExiting (tid : Tid) : PreservesStage (Exiting tid) := by
  intro child c last id task work clear out a old off cur row ph ran
  have prior : Exiting tid c.kernel := fun t found => old t found
  intro t found
  change last.kernel.task? tid = some t at found
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,mid,next,frame,eq⟩ := exit_cleanup_body a.handler.facts cur row st ran
    have tasks : mid.tasks = c.kernel.tasks := by cases frame; rfl
    rw [eq] at found
    change (mid.modifyTask id _).task? tid = some t at found
    rw [Procs.task?_modifyTask] at found
    split at found
    · obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp found
      simp [Task.exitWork]
    · exact prior t (by simpa only [KernelData.task?, tasks] using found)
  | release =>
    obtain ⟨_,_,_,tasks,_⟩ := exit_release_body a.handler a.sockets cur row ph st ran
    have hit : (VM.finishExitStage c.kernel id work .notify).task? tid = some t := by
      simpa only [KernelData.task?, tasks] using found
    rw [VM.finishExitStage_task] at hit
    split at hit
    · obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp [Task.exitWork]
    · exact prior t hit
  | notify =>
    obtain ⟨_,status,reported,events,ret,finish⟩ := exit_notify_exact a.handler.facts off cur row st ran
    have retired : Exiting tid (VM.retireExitTask c.kernel id task.process) := by
      intro b hit
      rw [ret.task tid] at hit
      split at hit
      · cases hit
      · exact prior b hit
    have marked : Exiting tid ((VM.retireExitTask c.kernel id task.process).modifyProcess id.toProcessId
        fun p => {p with groupExit := some status, leaderExitStatus := some reported}) :=
      fun b hit => retired b hit
    rcases ret.finish_choices a.handler.facts a.init a.quiet a.handler.ready.actions off finish with eq | eq
    · rw [eq] at found; exact marked t found
    · rw [eq] at found; exact marked.reap _ t found

/-- Copy of the private `stages` of `ExitGroupFrame`, for `Exiting`. -/
theorem stages {ctx last : Context} {tid owner child due clear v}
    (start : ExitGroupCall.State owner child {ctx.kernel with current := none}) (off : owner ≠ pid1)
    (held : Idle (Exiting tid) ctx.kernel) (ran : (Exit.runStages owner due clear).run ctx = .ok (v,last)) :
    ExitGroupCall.State owner child {last.kernel with current := none} ∧ Idle (Exiting tid) last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply loop_kept (I := fun k => ExitGroupCall.State owner child {k with current := none} ∧ Idle (Exiting tid) k)
    _ _ _ ⟨start,held⟩ looped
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
      cases hit : c.kernel.task? owner with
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
          have f := s.handler.facts.select (t := owner) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := s.selection (some owner) f
          refine ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some owner}})
            rfl hit phase off advanced, ?_⟩
          exact stageExiting tid (c := {c with kernel := {c.kernel with current := some owner}})
            selected held off rfl hit phase advanced
    · cases body; exact inv
  · cases body; exact inv

/-- After `Exit.group` by the lone child `tid`, `tid` is in exit work or retired. The walk is
`ExitGroupFrame.group`'s, with `Exiting` from the commit on. -/
theorem groupExiting {ctx last : Context} {tid task status out child}
    (h : ExitGroupCall.Active child ctx.kernel) (cur : ctx.kernel.current = some tid)
    (row : ctx.kernel.task? tid = some task) (off : tid ≠ pid1)
    (ran : (Exit.group status).run ctx = .ok (out,last)) : Exiting tid last.kernel := by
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
    have rooted : Idle (Exiting tid) c4.kernel := by
      rw [Files.commit_group_eq] at committed
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at committed
      cases chosen : ctx.kernel.process? task.process with
      | none => rw [chosen] at committed; contradiction
      | some g =>
        rw [chosen] at committed
        cases committed
        exact group_dead (proc := g) (.exited (status.setWidth 8).toNat) row
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, _, set, finish⟩ := run_bind_ok ran
      cases set; cases finish
      exact same5 ▸ rooted
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : ExitGroupCall.Active child {c.kernel with current := none})
          (kept : Idle (Exiting tid) c.kernel)
          (idle : ∀ x r, (x.fst != tid && ids.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit))
          (body : (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l)) :
          Exiting tid l.kernel := by
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨_,preserve⟩ := stages (.active prior) off kept staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine loop_kept (I := Idle (Exiting tid)) _ _
          (fun x _ c l v inv step => ?_) preserve looped
        have skip : (x.fst != tid && ids.any fun m => m.fst == x.fst) = false := by
          rw [solo]
          by_cases eq : x.1 = tid <;> simp [eq, Ne.symm]
        rw [idle x ⟨⟩ skip] at step
        cases step; exact inv
      -- lean-x86: the last holder is read as a `LastHolderChoice` (its admission check
      -- is part of the read), so the stages run with no further split.
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ after) (same6 ▸ same5 ▸ rooted)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

end ExitRows

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill
set_option quotPrecheck false in
local notation "AliveR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
set_option quotPrecheck false in
local notation "DyingR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill
set_option quotPrecheck false in
local notation "ExitsR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits

open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Procs Walk in
/-- The engine's `exit_group` reply leaves it in exit work or retired, and delivers no kill. -/
theorem exitGroupRows : ExitGroupRows := by
  intro h s w answers u es tid t saved inv src current child found phase number step
  have mi := src.machine
  obtain ⟨tracked, facts⟩ := mi.procs
  cases KernelFrame.reply mi step with
  | exit r current' found' phase' =>
    cases Option.some.inj (current.symm.trans current')
    rw [found'] at found
    cases Option.some.inj found
    rw [phase'] at phase
    cases phase
  | start current' found' phase' =>
    cases Option.some.inj (current.symm.trans current')
    rw [found'] at found
    cases Option.some.inj found
    rw [phase'] at phase
    cases phase
  | @syscall caller call r pending ran done_ =>
    obtain ⟨cur, at_, ph⟩ := pendingSyscall_lookup call
    cases Option.some.inj (current.symm.trans cur)
    cases Option.some.inj (found.symm.trans at_)
    cases Task.Phase.syscall.inj (phase.symm.trans ph)
    have nr : Engine.syscallNumber call.entry.context = 231 := BitVec.eq_of_toNat_eq number
    obtain ⟨exits, _⟩ := ExitGroupCall.dispatchResult mi facts call nr ran
    obtain ⟨kernel, events, _⟩ := completeSyscall_exits exits done_
    have prior : ExitGroupCall.Active tracked s.external := .of_machine mi facts
    have gone : ExitRows.Exiting tid r.kernel := by
      have ran' := ran
      rw [nr] at ran'
      refine (Walk.dispatch_rel (R := ExitRows.Exiting tid) (post := fun _ => True)
        (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ?_ ?_ ran').1
      · intro last out body
        refine ⟨?_, trivial⟩
        apply KernelFrame.stack_retries (Q := fun _ k => ExitRows.Exiting tid k) _ body
        intro c last out growth run
        have active := growth.induct_state prior (fun _ _ _ _ _ _ h => h.grow ..)
        exact ExitRows.groupExiting active (growth.quiet.current.trans cur)
          (by simpa only [KernelData.task?, growth.quiet.tasks] using at_) child run
      · intro mid u' old quiet t' hit
        exact old t' (by simpa only [KernelData.task?, quiet.tasks] using hit)
    refine ⟨fun t' hit => gone t' (kernel ▸ hit), ?_⟩
    obtain ⟨kill, noExit⟩ := KfSigkill.exit_group_rk inv mi
      (by simpa only [((facts.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Option.isSome_of_eq_some at_))).resolve_left child).symm] using facts) call nr ran
    cases delivered : Delivery tid ⟨s,.reply answers,u,es⟩ with
    | false => rfl
    | true =>
      exfalso
      change (AliveR tid s && (DyingR tid u || (ExitsR tid ⟨s,.reply answers,u,es⟩).any (fun
        | .killed sig _ => sig == Signal.SIGKILL
        | _ => false))) = true at delivered
      simp only [Bool.and_eq_true, Bool.or_eq_true] at delivered
      obtain ⟨live, dying | exited⟩ := delivered
      · have calm : KfSigkill.dyingK tid s.external = false := KfSigkill.calm_of_alive live
        have back : KfSigkill.dyingK tid s.external = true := kill.dying (kernel ▸ dying)
        rw [calm] at back
        cases back
      · obtain ⟨st, mem, killed⟩ := List.any_eq_true.mp exited
        obtain ⟨ev, seen, sel⟩ := List.mem_filterMap.mp mem
        cases ev with
        | exit q st' =>
          by_cases same : q = tid.toProcessId
          · subst same
            simp only [beq_self_eq_true, ite_true, Option.some.injEq] at sel
            subst sel
            have clean := noExit live st' (events ▸ seen)
            change KfSigkill.killedSig st' = true at killed
            rw [clean] at killed
            cases killed
          · simp [same] at sel
        | _ => simp at sel

end ProvableZdr.Gate.Proof.Extra.EngineReplay
