import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseStep
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ExitGroupStages
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Procs

/-- The final stage publishes the child and removes the selected task. Release
events already in the context precede the exit event in either publication case. -/
theorem notify {ctx : Context} {tid task work child} (active : ExitGroupCall.Active child ctx.kernel)
    (off : tid ≠ pid1) (selected : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (stage : work.stage = .notify) :
    ∃ next events, next.current = none ∧ next.task? tid = none ∧
      (Exit.advance work (some false)).run ctx =
        .ok (.exits,{ctx with kernel := next, events := ctx.events ++ events}) := by
  have facts := active.handler.facts
  have leader := facts.leaders tid task found
  obtain ⟨_,group⟩ := row_process facts.tasks found
  rw [leader] at group
  let k := VM.retireExitTask ctx.kernel tid tid.toProcessId
  have ret : Retirement ctx.kernel k tid := Retirement.retire _ _ _ _ found group
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  have atGroup := ret.other .namespaceInit other
  have atInit : k.task? pid1 = ctx.kernel.task? pid1 := by rw [ret.task,ite_eq_right off]
  have tables := ret.rest
  simp only [restView,Prod.mk.injEq] at tables
  have init : Pid1ProcessFacts k := by
    refine ⟨ret.root.trans active.init.rootNamespace,tables.2.2.2.2.2.2.1.trans active.init.reaper,?_,?_⟩
    · rw [atInit]; exact active.init.task
    · rw [atGroup]; exact active.init.group
  have quiet : Cleanup.Pid1SignalsQuiet k :=
    ⟨fun t hit => active.quiet.task t (atInit.symm.trans hit),fun p hit => active.quiet.group p (atGroup.symm.trans hit)⟩
  obtain ⟨_,proc,_,present,_⟩ := ret.group
  obtain ⟨next,finish,shape⟩ := finish_child_cases
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents) ret facts.parents)
    init quiet (fun p hit => active.handler.ready.actions .namespaceInit p (atGroup.symm.trans hit) _)
    other present (proc.groupExit.getD work.status) work.status
  refine ⟨next,[.exit tid.toProcessId (proc.groupExit.getD work.status)],?_,?_,?_⟩
  · rcases shape with rfl | rfl <;> exact ret.idle
  · exact (ret.finish_removed facts active.init active.quiet active.handler.ready.actions off active.handler.empty finish).2
  have same : k = (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.removedLeader) ctx.kernel tid task.process := by
    simp only [leader,k,VM.retireExitTask,show tid.toProcessId.leaderTid = tid from rfl,beq_self_eq_true,ite_true]
    rfl
  have noChildren := ret.noChildren facts off
  have noMembers := ret.noMembers facts.leaders
  rw [← leader,same] at present finish noMembers
  rw [same] at noChildren
  have body := notify_stage_of_last_leader (ctx := ctx) selected
    (by simpa only [KernelData.currentTask?,selected,Option.bind_some] using found)
    stage (by rw [leader]; rfl) (leader ▸ other) noChildren noMembers present finish
  rw [← leader]
  simpa only [Exit.advance,stage] using body

open Extra.KernelStop

private def select (k : KernelData) (tid : Tid) := {k with current := some tid}

private def phaseTask (task : Task) (w : Task.ExitWork) : Task := {task with phase := .exiting w}

private def park (k : KernelData) (tid : Tid) (w : Task.ExitWork) : KernelData :=
  {k.modifyTask tid (phaseTask · w) with current := none}

private theorem parkRow {k tid task} (row : k.task? tid = some task) (w : Task.ExitWork) :
    (park k tid w).task? tid = some (phaseTask task w) := by
  change (k.modifyTask tid _).task? tid = _
  simp [LinuxUserProofs.task?_modifyTask,row]

private theorem selectedActive {k tid task work child} (active : ExitGroupCall.Active child {k with current := none})
    (row : k.task? tid = some task) (phase : task.phase = .exiting work) :
    ExitGroupCall.Active child (select k tid) := by
  apply active.selection (some tid)
  exact active.handler.facts.select (t := tid) (target := task) row
    (fun _ _ eq => by rw [phase] at eq; cases eq) (fun eq => by rw [phase] at eq; cases eq) (by rw [phase]; rfl)

private theorem activeAfter {c final : Context} {tid task work out child clear nextTask}
    (active : ExitGroupCall.Active child c.kernel) (off : tid ≠ pid1) (selected : c.kernel.current = some tid)
    (row : c.kernel.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run c = .ok (out,final)) (present : final.kernel.task? tid = some nextTask) :
    ExitGroupCall.Active child {final.kernel with current := none} := by
  cases active.stage selected row phase off ran with
  | active h => exact h
  | removed _ gone => exact (Option.some_ne_none _ (present.symm.trans gone)).elim

/-- A queued engine that never held a wait completes all four stages in the
caller-selected packet. Each stage leaves the remaining answers untouched. -/
theorem finish {k : KernelData} {tid task child} (active : ExitGroupCall.Active child {k with current := none})
    (tables : ReleaseTables k) (off : tid ≠ pid1) (row : k.task? tid = some task) (robust : task.robustHead = 0)
    (status : ExitStatus) (phase : task.phase = .exiting ⟨status,.cleanup,none,none,false⟩)
    (answers : List Answer) (cpu : CpuInfo) :
    ∃ next events, next.current = none ∧ next.task? tid = none ∧
      (Exit.runStages tid (clear := some false)).run ⟨k,answers,[],some [],cpu⟩ =
        .ok ((),⟨next,answers,events,some [],cpu⟩) := by
  let w₀ : Task.ExitWork := ⟨status,.cleanup,none,none,false⟩
  let w₁ : Task.ExitWork := {w₀ with status := ((k.process? task.process).bind (·.groupExit)).getD status, pfExiting := true}
  let w₂ : Task.ExitWork := {w₁ with stage := .release}
  let w₃ : Task.ExitWork := {w₂ with stage := .notify}
  let k₁ := park k tid w₁
  let k₂ := park k₁ tid w₂
  let t₁ := phaseTask task w₁
  let t₂ := phaseTask t₁ w₂
  have row₁ : k₁.task? tid = some t₁ := parkRow row w₁
  have row₂ : k₂.task? tid = some t₂ := parkRow row₁ w₂
  have current {g : KernelData} {t} (hit : g.task? tid = some t) : (select g tid).currentTask? = some t := by
    exact hit
  have a₀ : (Exit.advance w₀ (some false)).run ⟨select k tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₁,answers,[],some [],cpu⟩) := by
    simp [Exit.advance,getCurrentTask,current (g := k) row,getCurrent,show (select k tid).current = some tid from rfl,
      w₀,w₁,k₁,park,phaseTask,modifyKernel,setKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
    repeat' apply And.intro
    all_goals rfl
  have a₁ : (Exit.advance w₁ (some false)).run ⟨select k₁ tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₂,answers,[],some [],cpu⟩) := by
    have zero : t₁.robustHead = 0 := robust
    simp [Exit.advance,getCurrentTask,current (g := k₁) row₁,getCurrent,show (select k₁ tid).current = some tid from rfl,
      w₁,w₀,Exit.cleanup,Exit.robustCleanup,zero,k₂,w₂,park,phaseTask,modifyKernel,setKernel,bind,
      StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
      modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
    repeat' apply And.intro
    all_goals rfl
  let base := VM.finishExitStage (select k₂ tid) tid w₂ .notify
  have baseTables : ReleaseTables base := tables.frame rfl rfl rfl rfl
  obtain ⟨k₃,es,released⟩ := departed_progress (task := t₂) baseTables
  have a₂ : (Exit.advance w₂ (some false)).run ⟨select k₂ tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₃,answers,es,some [],cpu⟩) := by
    obtain ⟨run, rfl⟩ := KernelData.releaseDepartedE_ok released
    rw [VM.exit_release_run (select k₂ tid) tid t₂ w₂ (some false) answers [] (some []) cpu rfl row₂ rfl,run]
    have same : KernelData.releaseOutputs (select k₂ tid) k₃ = KernelData.releaseOutputs base k₃ :=
      KernelData.releaseOutputs_congr rfl
    simp only [setReleased_run, same, List.nil_append]
    try rfl
  let t₃ := phaseTask t₂ w₃
  have row₃ : k₃.task? tid = some t₃ := by
    have kept := (release_departed_files baseTables released).tasks
    have hit : base.task? tid = some t₃ := parkRow row₂ w₃
    simpa only [KernelData.task?,kept] using hit
  have b₀ := selectedActive active row phase
  have b₁ := selectedActive (activeAfter b₀ off rfl row phase a₀ row₁) row₁ (show t₁.phase = .exiting w₁ from rfl)
  have b₂ := selectedActive (activeAfter b₁ off rfl row₁ rfl a₁ row₂) row₂ (show t₂.phase = .exiting w₂ from rfl)
  have b₃ := selectedActive (activeAfter b₂ off rfl row₂ rfl a₂ row₃) row₃ (show t₃.phase = .exiting w₃ from rfl)
  obtain ⟨next,ev,idle,gone,a₃⟩ := notify (ctx := ⟨select k₃ tid,answers,es,some [],cpu⟩) (work := w₃) b₃ off rfl row₃ rfl
  refine ⟨next,es ++ ev,idle,gone,?_⟩
  dsimp only [StateT.run,select] at a₀ a₁ a₂ a₃
  have f₀ : (k.task? tid).bind Task.exitWork = some w₀ := by simp [row,Task.exitWork,phase,w₀]
  have f₁ : (k₁.task? tid).bind Task.exitWork = some w₁ := by rw [row₁]; rfl
  have f₂ : (k₂.task? tid).bind Task.exitWork = some w₂ := by rw [row₂]; rfl
  have f₃ : (k₃.task? tid).bind Task.exitWork = some w₃ := by rw [row₃]; rfl
  simp [Exit.runStages,f₀,f₁,f₂,f₃,w₀,w₁,w₂,w₃,setKernel,modify,modifyGet,MonadStateOf.modifyGet,
    StateT.modifyGet,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
    StateT.run,Except.bind,Except.pure,a₀,a₁,a₂,a₃]

end ProvableZdr.Gate.Proof.EngineProjectionCases.ExitGroupStages
