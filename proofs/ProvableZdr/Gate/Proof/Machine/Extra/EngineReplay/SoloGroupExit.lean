import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRaw
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

private theorem SoloRaw.current {tid k} (h : SoloRaw tid k) (sel : Option Tid) : SoloRaw tid {k with current := sel} :=
  ⟨⟨⟨h.1.1.owner,h.1.1.group⟩,h.1.2.1,h.1.2.2⟩,h.2⟩

private theorem SoloRaw.exitWork {tid k} (h : SoloRaw tid k) (w : Task.ExitWork) (noWait : w.wait = none) :
    SoloRaw tid {k.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  apply SoloRaw.current
  refine ⟨⟨h.1.1.modifyTask _ _ (fun _ => rfl),h.1.2.1.modify _ _ (fun _ _ => noWait),h.1.2.2⟩,?_⟩
  intro t tab fd slot f row table desc hit
  rw [task?_modifyTask,ite_eq_left rfl] at row
  obtain ⟨prior,found,rfl⟩ := Option.map_eq_some_iff.mp row
  exact h.2 found table desc hit

private theorem SoloRaw.empty {tid k} (gone : k.tasks.isEmpty = true) (actions : Files.defaultActions k) : SoloRaw tid k := by
  have absent (id) : k.task? id = none := Std.TreeMap.getElem?_of_isEmpty gone
  exact ⟨⟨⟨fun id t row => by simp [absent] at row,fun t row => by simp [absent] at row⟩,
    fun id t row => by simp [absent] at row,actions⟩,fun row => by simp [absent] at row⟩

/-- All three inline exit stages preserve the local process condition. Notification
retires the last task, making its owner lookup vacuous. -/
theorem soloAdvanceRaw {tid work clear} {ctx last : Context} {out task}
    (h : SoloRaw tid ctx.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : SoloRaw tid last.kernel := by
  have wait : work.wait = none := by simpa only [phase,SoloMode] using h.1.2.1 tid task row
  cases stage : work.stage with
  | cleanup =>
    have waits : GateWaits ctx.kernel := by
      intro id t entry wt hit blocked
      have mode := h.1.2.1 id t hit
      simp only [blocked,SoloMode] at mode
    obtain ⟨_,v,w,frame,kept,eq⟩ := cleanupRaw cur row waits stage ran
    exact eq ▸ (h.memory frame).exitWork w (kept.trans wait)
  | release =>
    let k := ctx.kernel
    let base := finishExitStage k tid work .notify
    let marked := {task with phase := .exiting {work with stage := .notify}}
    have one := h.1.1.singleton row
    have rows : base.tasks.toList = [(tid,marked)] :=
      (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify) k tid task _ row one
    -- lean-x86: `releaseDeparted` returns the kernel alone, and the stage installs it
    -- with `setReleased`.
    have released : base.releaseDeparted [task] = .ok base :=
      releaseDeparted_terminal (k := base) (departed := [task])
        (by simp [rows,marked,Task.holdsResources,Task.exitWork])
    have raw := exit_release_run k tid task work clear ctx.answers ctx.events ctx.failedGrowths ctx.cpu cur row stage
    rw [released] at raw
    rw [raw] at ran
    first
      | (cases ran; exact h.exitWork _ wait)
      | (simp only [setReleased_run] at ran; cases ran; exact h.exitWork _ wait)
  | notify =>
    obtain ⟨proc,group,_⟩ := h.1.1.group task row
    have pid := (h.1.1.owner _ _ row).2
    have group : ctx.kernel.process? task.process = some proc := pid ▸ group
    let retired := retireExitTask ctx.kernel tid task.process
    have empty := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty)
      ctx.kernel tid task row (h.1.1.singleton row)
    obtain ⟨f,_,lookup⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.retire)
      ctx.kernel tid task.process task.process
    have entry : retired.process? task.process = some (f proc) := by rw [lookup,group]; rfl
    obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid task (f proc)
      ctx empty entry (by simp [ProcessId.requireNotGlobalInit,pid,ordinary])
      (fun bad => (ordinary (pid ▸ bad)).elim)
    have list : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
    have check : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) adopted task.process).run ctx = .ok ((),ctx) := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
      simp [ProcessId.requireNotGlobalInit,pid,ordinary]; rfl
    have currentTask : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,cur,row]
    have actions := (Files.MetaWalk.Yields.exitAdvance work clear ran).1.actions h.1.2.2
    apply SoloRaw.empty _ actions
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

/-- The stage loop also allows an already-retired member. It consults the
current task table before running each stage for that member. -/
theorem soloRunStages {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (who stages clear) :
    Files.WriteActions.KernelKeeps (SoloRaw tid) (Exit.runStages who stages clear) := by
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
      obtain rfl := (inv.1.1.owner who t row).1
      exact soloAdvanceRaw (ctx := {c with kernel := {c.kernel with current := some who}})
        (inv.current _) ordinary rfl row phase advanced
    · cases action; exact inv
  · cases action; exact inv

/-- Group commitment marks the members that actually occur in the source task table. -/
private theorem soloCommit {tid pid status} :
    Files.WriteActions.KernelKeeps (SoloRaw tid)
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status) := by
  intro ctx last members h ran
  have departs := (Departs.commitGroup ran).2
  have files : SoloNonSocket tid last.kernel := by
    intro t tab fd slot opened row atTab desc hit n
    obtain ⟨before,prior,task⟩ := departs.tasks _ _ row
    obtain ⟨oldTab,table,«slots»⟩ := departs.tables t.fileTable tab atTab
    obtain ⟨f,earlier,_,kept⟩ := departs.files.opened _ _ hit
    have plain := h.2 prior (task.2.1 ▸ table) («slots» _ _ desc) earlier
    rcases kept with eq | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩
    · exact eq ▸ plain n
    all_goals simp [eq]
  have act := (Files.MetaWalk.Action.commitGroup pid status ran).actions h.1.2.2
  refine ⟨⟨?_,?_,act⟩,files⟩
  all_goals
    rw [Files.commit_group_eq] at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
    cases chosen : ctx.kernel.process? pid with
    | none => rw [chosen] at ran; contradiction
    | some group =>
      rw [chosen] at ran
      cases ran
      let ms := ctx.kernel.threadsInOrder pid
      first
      | (let held := h.1.1.staged pid group status ms; exact ⟨held.owner,held.group⟩)
      | (apply h.1.2.1.staged pid group status ms
         intro p listed
         simp only [ms,KernelData.threadsInOrder,List.mem_mergeSort,List.mem_filter] at listed
         have mode := h.1.2.1 p.1 p.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed.1)
         cases ph : p.2.phase <;> simp only [SoloMode,ph] at mode <;> simp [Task.heldWait,ph,mode] <;> contradiction)

/-- SIGPIPE can take the synchronous group-fatal path inside a write. Its
commit and inline exit work use the same task and file facts as exit_group. -/
theorem soloFatalRaw {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (pid status) :
    Files.WriteActions.KernelKeeps (SoloRaw tid) (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  rw [Files.check_init_exit_eq]
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read (Execs.reads_liftRequire _)) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq soloCommit (fun members => ?_)
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq (fun h ran => ?_) (fun _ => ?_)
  · cases ran; exact SoloRaw.current h none
  · split
    · refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => Files.WriteActions.KernelKeeps.ret _)
      intro c last v h ran
      apply Walk.loop_kept _ _ _ h ran
      intro x _ _ _ _
      apply Files.WriteActions.KernelKeeps.seq (soloRunStages ordinary _ _ _)
      intro _; exact Files.WriteActions.KernelKeeps.ret _
    · exact Files.WriteActions.KernelKeeps.ret _

/-- The yielding reply and the inline reply both return the exiting outcome.
An inline reply visits every stage against the then-current task table. -/
private theorem soloGroup {tid} {ctx last : Context} {status out} (h : SoloRaw tid ctx.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (body : (Exit.group status).run ctx = .ok (out,last)) :
    SoloRaw tid last.kernel ∧ out = .exits := by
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
    have marked : SoloRaw tid c4.kernel := soloCommit h commit
    have unguarded := Walk.run_unless afterCommit
    obtain ⟨yield,c5,readYield,afterYield⟩ := run_bind_ok unguarded
    -- lean-x86: exit_group reads an `Exit.YieldChoice`, then an `Exit.LastHolderChoice`.
    have kept := Walk.Reads.yieldChoice readYield
    split at afterYield
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok afterYield
      cases set; cases done_
      exact ⟨(kept ▸ marked : SoloRaw tid c5.kernel).current none,rfl⟩
    · have k := Transfers.run_get_bind afterYield
      try dsimp only at k
      obtain ⟨choice,c6,read,rest⟩ := run_bind_ok k
      have same := Walk.Reads.lastHolder _ _ read
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : SoloRaw tid c.kernel)
          (each : ∀ x r, Files.WriteActions.KernelKeeps (SoloRaw tid) (f x r))
          (ran : (do
            Exit.runStages who [.cleanup,.release,.notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o,l)) : SoloRaw tid l.kernel ∧ o = .exits := by
        obtain ⟨_,c7,staged,afterStage⟩ := run_bind_ok ran
        have alive := soloRunStages ordinary _ _ _ prior staged
        obtain ⟨_,c8,looped,tail⟩ := run_bind_ok afterStage
        cases tail
        exact ⟨Walk.loop_kept _ _ (fun x _ _ _ _ => each x ⟨⟩) alive looped,rfl⟩
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at rest
      apply finish (same ▸ kept ▸ marked) _ rest
      intro x r
      split
      · apply Files.WriteActions.KernelKeeps.seq (soloRunStages ordinary _ _ _)
        intro _; exact Files.WriteActions.KernelKeeps.ret _
      · exact Files.WriteActions.KernelKeeps.ret _

set_option maxHeartbeats 600000 in
theorem soloExitGroup {tid k raw ans cpu r} (h : SoloRaw tid k) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (ran : Syscalls.execute k 231 raw ans cpu = .ok r) : SoloRaw tid r.kernel ∧ r.outcome = .exits := by
  apply Walk.dispatch_rel (handler := fun a => growingStacks (Exit.group (a.arg1.setWidth 32)))
    (R := SoloRaw tid) (post := (· = .exits)) rfl _ SoloRaw.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out k => SoloRaw tid k ∧ out = .exits) _ body
  intro c l v grows actual
  exact soloGroup (h.quiet grows.quiet) ordinary actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay
