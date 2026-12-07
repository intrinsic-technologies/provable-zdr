import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupRaw
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillDeliver
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

theorem SoloGroupLive.exitingUpdate {tid} {k : KernelData} {task : Task} (w : Task.ExitWork) (row : k.task? tid = some task) :
    SoloGroupLive tid {k.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  apply SoloGroupLive.ofExiting (t := {task with phase := .exiting w}) (work := w) _ rfl
  change (k.modifyTask tid _).task? tid = _
  simp [task?_modifyTask,row]

theorem SoloRawG.current {tid k} (h : SoloRawG tid k) (sel : Option Tid) : SoloRawG tid {k with current := sel} :=
  ⟨⟨⟨⟨h.1.1.1.owner,h.1.1.1.group⟩,h.1.1.2.1,h.1.1.2.2⟩,h.1.2⟩,h.2⟩

private theorem SoloGroupLive.empty {tid} {k : KernelData} (gone : k.tasks.isEmpty = true) : SoloGroupLive tid k := by
  intro t row
  have absent : k.task? tid = none := Std.TreeMap.getElem?_of_isEmpty gone
  simp [absent] at row

/-- The robust half of `soloAdvanceRaw`. -/
theorem soloAdvanceG {tid work clear} {ctx last : Context} {out task}
    (h : SoloRawG tid ctx.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : SoloRawG tid last.kernel := by
  refine ⟨soloAdvanceRaw h.1 ordinary cur row phase ran,?_⟩
  have wait : work.wait = none := by simpa only [phase,SoloMode] using h.1.1.2.1 tid task row
  cases stage : work.stage with
  | cleanup =>
    have waits : GateWaits ctx.kernel := by
      intro id t entry wt hit blocked
      have mode := h.1.1.2.1 id t hit
      simp only [blocked,SoloMode] at mode
    obtain ⟨_,v,w,frame,_,eq⟩ := cleanupRaw cur row waits stage ran
    rw [eq]
    apply SoloGroupLive.exitingUpdate w
    cases frame
    exact row
  | release =>
    let k := ctx.kernel
    let base := finishExitStage k tid work .notify
    let marked := {task with phase := .exiting {work with stage := .notify}}
    have one := h.1.1.1.singleton row
    have rows : base.tasks.toList = [(tid,marked)] :=
      (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify) k tid task _ row one
    -- lean-x86: the release arm matches on `releaseDeparted` (`Except String KernelData`)
    -- and installs the result with `setReleased`.
    have released : base.releaseDeparted [task] = .ok base :=
      releaseDeparted_terminal (k := base) (departed := [task])
        (by simp [rows,marked,Task.holdsResources,Task.exitWork])
    have raw := exit_release_run k tid task work clear ctx.answers ctx.events ctx.failedGrowths ctx.cpu cur row stage
    rw [released] at raw
    rw [raw] at ran
    first
      | (cases ran; exact SoloGroupLive.exitingUpdate _ row)
      | (simp only [setReleased_run] at ran; cases ran; exact SoloGroupLive.exitingUpdate _ row)
      | (rw [setReleased_run] at ran; cases ran; exact SoloGroupLive.exitingUpdate _ row)
  | notify =>
    obtain ⟨proc,group,_⟩ := h.1.1.1.group task row
    have pid := (h.1.1.1.owner _ _ row).2
    have group : ctx.kernel.process? task.process = some proc := pid ▸ group
    let retired := retireExitTask ctx.kernel tid task.process
    have empty := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty)
      ctx.kernel tid task row (h.1.1.1.singleton row)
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
    apply SoloGroupLive.empty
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
theorem soloRunStagesG {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (who stages clear) :
    Files.WriteActions.KernelKeeps (SoloRawG tid) (Exit.runStages who stages clear) := by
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
      exact soloAdvanceG (ctx := {c with kernel := {c.kernel with current := some who}})
        (inv.current _) ordinary rfl row phase advanced
    · cases action; exact inv
  · cases action; exact inv

/-- Group commitment stages only members in the source table, none of them `.starting`. -/
private theorem soloCommitG {tid pid status} :
    Files.WriteActions.KernelKeeps (SoloRawG tid)
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status) := by
  intro ctx last members h ran
  refine ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloGroupExit
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloCommit) h.1 ran,?_⟩
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    have own := h.1.1.1
    cases atTask : ctx.kernel.task? tid with
    | some t =>
      have ident := (own.owner _ _ atTask).2
      by_cases same : pid = t.process
      · subst pid
        have leaders : Procs.TaskLeaders ctx.kernel := by
          intro id v hit
          obtain ⟨rfl,eq⟩ := own.owner _ _ hit
          exact eq
        intro v hit active
        exact (KfSigkill.staged_exiting leaders atTask group status v hit active).elim
      · have noMembers : ctx.kernel.threadsInOrder pid = [] := by
          simp [KernelData.threadsInOrder,own.singleton atTask,Ne.symm same]
        rw [noMembers]
        intro v hit active p found
        simp only [startGroupExitMembers,List.foldl_nil] at hit found
        rw [Procs.process?_modifyProcess] at found
        split at found
        · grind
        · exact h.2 v hit active p found
    | none =>
      have empty : ctx.kernel.tasks.toList = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        rintro ⟨id,v⟩ mem
        have row := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
        obtain ⟨rfl,_⟩ := own.owner _ _ row
        cases atTask.symm.trans row
      have noMembers : ctx.kernel.threadsInOrder pid = [] := by simp [KernelData.threadsInOrder,empty]
      rw [noMembers]
      intro v hit
      change ctx.kernel.task? tid = some v at hit
      simp [atTask] at hit

/-- `soloFatalRaw`, carrying `SoloRobust`. -/
theorem soloFatalG {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (pid status) :
    Files.WriteActions.KernelKeeps (SoloRawG tid) (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  rw [Files.check_init_exit_eq]
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read (Execs.reads_liftRequire _)) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq soloCommitG (fun members => ?_)
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq (fun h ran => ?_) (fun _ => ?_)
  · cases ran; exact SoloRawG.current h none
  · split
    · refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => Files.WriteActions.KernelKeeps.ret _)
      intro c last v h ran
      apply Walk.loop_kept _ _ _ h ran
      intro x _ _ _ _
      apply Files.WriteActions.KernelKeeps.seq (soloRunStagesG ordinary _ _ _)
      intro _; exact Files.WriteActions.KernelKeeps.ret _
    · exact Files.WriteActions.KernelKeeps.ret _

private theorem soloGroupG {tid} {ctx last : Context} {status out} (h : SoloRawG tid ctx.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (body : (Exit.group status).run ctx = .ok (out,last)) :
    SoloRawG tid last.kernel ∧ out = .exits := by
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
    have marked : SoloRawG tid c4.kernel := soloCommitG h commit
    have unguarded := Walk.run_unless afterCommit
    obtain ⟨yield,c5,readYield,afterYield⟩ := run_bind_ok unguarded
    -- lean-x86: `Exit.YieldChoice.read` and `Exit.LastHolderChoice.read` replace
    -- `yieldRequested` and the clear-tid answer; both only read.
    have kept := Walk.Reads.yieldChoice readYield
    split at afterYield
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok afterYield
      cases set; cases done_
      exact ⟨(kept ▸ marked : SoloRawG tid c5.kernel).current none,rfl⟩
    · have k := Transfers.run_get_bind afterYield
      try dsimp only at k
      obtain ⟨choice,c6,answer,rest⟩ := run_bind_ok k
      have same := Walk.Reads.lastHolder _ _ answer
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : SoloRawG tid c.kernel)
          (each : ∀ x r, Files.WriteActions.KernelKeeps (SoloRawG tid) (f x r))
          (ran : (do
            Exit.runStages who [.cleanup,.release,.notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o,l)) : SoloRawG tid l.kernel ∧ o = .exits := by
        obtain ⟨_,c7,staged,afterStage⟩ := run_bind_ok ran
        have alive := soloRunStagesG ordinary _ _ _ prior staged
        obtain ⟨_,c8,looped,tail⟩ := run_bind_ok afterStage
        cases tail
        exact ⟨Walk.loop_kept _ _ (fun x _ _ _ _ => each x ⟨⟩) alive looped,rfl⟩
      obtain ⟨holder,admitted⟩ := choice
      try dsimp only at rest
      apply finish (same ▸ kept ▸ marked) _ rest
      intro x r
      split
      · apply Files.WriteActions.KernelKeeps.seq (soloRunStagesG ordinary _ _ _)
        intro _; exact Files.WriteActions.KernelKeeps.ret _
      · exact Files.WriteActions.KernelKeeps.ret _

set_option maxHeartbeats 600000 in
theorem soloExitGroupG {tid k raw ans cpu r} (h : SoloRawG tid k) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (ran : Syscalls.execute k 231 raw ans cpu = .ok r) : SoloRawG tid r.kernel ∧ r.outcome = .exits := by
  apply Walk.dispatch_rel (handler := fun a => growingStacks (Exit.group (a.arg1.setWidth 32)))
    (R := SoloRawG tid) (post := (· = .exits)) rfl _ SoloRawG.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out k => SoloRawG tid k ∧ out = .exits) _ body
  intro c l v grows actual
  exact soloGroupG (h.quiet grows.quiet) ordinary actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
