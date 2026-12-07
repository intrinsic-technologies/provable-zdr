import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobustRaw
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

/-! `SoloRobust` through exit_group and the synchronous group-fatal path. These follow
`SoloGroupExit`. Group commitment stages members that never are `.starting`,
so no startup store of the child TID appears. An inline exit runs cleanup, release and
notification, and notification retires the last task. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

local macro "lx_checkInitExit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))
local macro "lx_commitGroup%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))

theorem SoloRawR.current {tid k} (h : SoloRawR tid k) (sel : Option Tid)
    (ok : ∀ x, sel = some x → ∃ t, k.task? x = some t) : SoloRawR tid {k with current := sel} := by
  refine ⟨⟨⟨⟨h.1.1.1.owner,h.1.1.1.group⟩,h.1.1.2.1,h.1.1.2.2⟩,h.1.2⟩,?_⟩
  cases sel with
  | none => exact h.2.unselect
  | some x =>
    obtain ⟨t,row⟩ := ok x rfl
    exact h.2.select row

/-- The robust half of `soloAdvanceRaw`. -/
theorem soloAdvanceR {tid work clear} {ctx last : Context} {out task}
    (h : SoloRawR tid ctx.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : SoloRawR tid last.kernel := by
  refine ⟨soloAdvanceRaw h.1 ordinary cur row phase ran,?_⟩
  have wait : work.wait = none := by simpa only [phase,SoloMode] using h.1.1.2.1 tid task row
  have store : work.childTidStore = none := (h.2.rows _ _ row).2 work (by simp [Task.exitWork,phase])
  cases stage : work.stage with
  | cleanup =>
    have waits : GateWaits ctx.kernel := by
      intro id t entry wt hit blocked
      have mode := h.1.1.2.1 id t hit
      simp only [blocked,SoloMode] at mode
    obtain ⟨_,v,w,tasks,notify,vcur,kept,eq⟩ := SoloRobust.cleanupRows cur row waits stage ran
    rw [eq]
    exact (h.2.of_tables tasks notify (fun x sel => vcur ▸ sel)).exitWork tid w (kept store)
  | release =>
    let k := ctx.kernel
    let base := finishExitStage k tid work .notify
    let marked := {task with phase := .exiting {work with stage := .notify}}
    have one := h.1.1.1.singleton row
    have rows : base.tasks.toList = [(tid,marked)] :=
      Src.Copies.aloneModify k tid task _ row one
    -- lean-x86: `releaseDeparted` returns the kernel alone, and the stage installs it
    -- with `setReleased`.
    have released : base.releaseDeparted [task] = .ok base :=
      releaseDeparted_terminal (k := base) (departed := [task])
        (by simp [rows,marked,Task.holdsResources,Task.exitWork])
    have raw := exit_release_run k tid task work clear ctx.answers ctx.events ctx.failedGrowths ctx.cpu cur row stage
    rw [released] at raw
    rw [raw] at ran
    first
      | (cases ran; exact h.2.exitWork tid _ store)
      | (simp only [setReleased_run] at ran; cases ran; exact h.2.exitWork tid _ store)
  | notify =>
    obtain ⟨proc,group,_⟩ := h.1.1.1.group task row
    have pid := (h.1.1.1.owner _ _ row).2
    have group : ctx.kernel.process? task.process = some proc := pid ▸ group
    let retired := retireExitTask ctx.kernel tid task.process
    have empty := Src.Copies.retired_empty
      ctx.kernel tid task row (h.1.1.1.singleton row)
    obtain ⟨f,_,lookup⟩ := Src.Copies.ProcessesKept.retire
      ctx.kernel tid task.process task.process
    have entry : retired.process? task.process = some (f proc) := by rw [lookup,group]; rfl
    obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid task (f proc)
      ctx empty entry (by simp [ProcessId.requireNotGlobalInit,pid,ordinary])
      (fun bad => (ordinary (pid ▸ bad)).elim)
    have list : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
    have check : ((lx_checkInitExit%) adopted task.process).run ctx = .ok ((),ctx) := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
      simp [ProcessId.requireNotGlobalInit,pid,ordinary]; rfl
    have currentTask : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,cur,row]
    apply SoloRobust.empty
    simp only [Exit.advance,getCurrent,getCurrentTask,cur,currentTask,stage,
      StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at ran
    simp only [retired,retireExitTask] at reparent
    rw [reparent] at ran
    simp only [bind,Except.bind,list,List.any_nil,Bool.false_eq_true,ite_false] at ran
    simp only [StateT.bind,StateT.run] at check ran
    rw [check] at ran
    simp only [bind,Except.bind,found,finishProcess_last adopted _ q _ _ found gone] at ran
    cases parent : q.parentThread.isSome <;> simp only [parent,Bool.false_eq_true,ite_false,ite_true] at ran
    · cases ep : q.externalParent.isNone <;> rw [ep] at ran <;> cases ran <;> exact gone
    · cases ran

/-- `soloRunStages`, carrying `SoloRobust`. -/
theorem soloRunStagesR {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (who stages clear) :
    Files.WriteActions.KernelKeeps (SoloRawR tid) (Exit.runStages who stages clear) := by
  intro ctx last v h ran
  unfold Exit.runStages at ran
  obtain ⟨_,mid,looped,tail⟩ := run_bind_ok ran
  cases tail
  refine Walk.loop_kept _ _ (fun due _ c l v inv body => ?_) h looped
  have action := Transfers.run_get_bind body
  try dsimp only at action
  split at action
  · rename_i work picked
    split at action
    · obtain ⟨_,c1,set,rest⟩ := run_bind_ok action
      cases set
      obtain ⟨_,c2,advanced,finish⟩ := run_bind_ok rest
      cases finish
      obtain ⟨t,row,exiting⟩ := Option.bind_eq_some_iff.mp picked
      have phase : t.phase = .exiting work := by
        unfold Task.exitWork at exiting
        split at exiting
        · cases exiting; assumption
        · contradiction
      obtain rfl := (inv.1.1.1.owner who t row).1
      exact soloAdvanceR (ctx := {c with kernel := {c.kernel with current := some who}})
        (inv.current _ (fun x hx => ⟨t,by cases hx; exact row⟩)) ordinary rfl row phase advanced
    · cases action; exact inv
  · cases action; exact inv

/-- Group commitment stages only members in the source table, none of them `.starting`. -/
private theorem soloCommitR {tid pid status} :
    Files.WriteActions.KernelKeeps (SoloRawR tid)
      ((lx_commitGroup%) pid status) := by
  intro ctx last members h ran
  refine ⟨Src.Copies.soloCommit h.1 ran,?_⟩
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    refine h.2.stagedFold h.1.1.2.1 _ (fun p listed => ?_) _ _ ?_ ?_ ?_
    · simp only [KernelData.threadsInOrder,List.mem_mergeSort,List.mem_filter] at listed
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed.1
    all_goals rfl

/-- `soloFatalRaw`, carrying `SoloRobust`. -/
theorem soloFatalR {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (pid status) :
    Files.WriteActions.KernelKeeps (SoloRawR tid) (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  rw [Files.check_init_exit_eq]
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read (Execs.reads_liftRequire _)) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq soloCommitR (fun members => ?_)
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq (fun h ran => ?_) (fun _ => ?_)
  · cases ran; exact SoloRawR.current h none (fun _ h => nomatch h)
  · split
    · refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => Files.WriteActions.KernelKeeps.ret _)
      intro c last v h ran
      apply Walk.loop_kept _ _ _ h ran
      intro x _ _ _ _
      apply Files.WriteActions.KernelKeeps.seq (soloRunStagesR ordinary _ _ _)
      intro _; exact Files.WriteActions.KernelKeeps.ret _
    · exact Files.WriteActions.KernelKeeps.ret _

private theorem soloGroupR {tid} {ctx last : Context} {status out} (h : SoloRawR tid ctx.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (body : (Exit.group status).run ctx = .ok (out,last)) :
    SoloRawR tid last.kernel ∧ out = .exits := by
  unfold Exit.group at body
  obtain ⟨who,c1,getId,afterId⟩ := run_bind_ok body
  obtain ⟨same,sel⟩ := run_getCurrent getId
  subst c1
  obtain ⟨task,c2,getTask,afterTask⟩ := run_bind_ok afterId
  obtain ⟨same,atTask⟩ := run_getCurrentTask getTask
  subst c2
  have read := Transfers.run_get_bind afterTask
  try dsimp only at read
  obtain ⟨_,c3,checked,afterCheck⟩ := run_bind_ok read
  rw [Files.check_init_exit_eq] at checked
  cases permitted : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [permitted] at checked; contradiction
  | ok v =>
    simp only [permitted,liftRequire] at checked
    cases checked
    obtain ⟨members,c4,commit,afterCommit⟩ := run_bind_ok afterCheck
    have marked : SoloRawR tid c4.kernel := soloCommitR h commit
    have unguarded := Walk.run_unless afterCommit
    obtain ⟨yield,c5,readYield,afterYield⟩ := run_bind_ok unguarded
    -- lean-x86: exit_group reads an `Exit.YieldChoice`, then an `Exit.LastHolderChoice`.
    have kept := Walk.Reads.yieldChoice readYield
    split at afterYield
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok afterYield
      cases set; cases done_
      exact ⟨(kept ▸ marked : SoloRawR tid c5.kernel).current none (fun _ h => nomatch h),rfl⟩
    · have k := Transfers.run_get_bind afterYield
      try dsimp only at k
      obtain ⟨choice,c6,read,rest⟩ := run_bind_ok k
      have same := Walk.Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : SoloRawR tid c.kernel)
          (each : ∀ x r, Files.WriteActions.KernelKeeps (SoloRawR tid) (f x r))
          (ran : (do
            Exit.runStages who [.cleanup,.release,.notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o,l)) : SoloRawR tid l.kernel ∧ o = .exits := by
        obtain ⟨_,c7,staged,afterStage⟩ := run_bind_ok ran
        have alive := soloRunStagesR ordinary _ _ _ prior staged
        obtain ⟨_,c8,looped,tail⟩ := run_bind_ok afterStage
        cases tail
        exact ⟨Walk.loop_kept _ _ (fun x _ _ _ _ => each x ⟨⟩) alive looped,rfl⟩
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at rest
      apply finish (same ▸ kept ▸ marked) _ rest
      intro x r
      split
      · apply Files.WriteActions.KernelKeeps.seq (soloRunStagesR ordinary _ _ _)
        intro _; exact Files.WriteActions.KernelKeeps.ret _
      · exact Files.WriteActions.KernelKeeps.ret _

set_option maxHeartbeats 600000 in
theorem soloExitGroupR {tid k raw ans cpu r} (h : SoloRawR tid k) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (ran : Syscalls.execute k 231 raw ans cpu = .ok r) : SoloRawR tid r.kernel ∧ r.outcome = .exits := by
  apply dispatchN (handler := fun a => growingStacks (Exit.group (a.arg1.setWidth 32)))
    (R := SoloRawR tid) (post := (· = .exits)) rfl _ SoloRawR.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out k => SoloRawR tid k ∧ out = .exits) _ body
  intro c l v grows actual
  exact soloGroupR (h.quiet grows.quiet (SoloNotify.grows grows)) ordinary actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
