import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitStages
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseProgress
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseTables

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Procs.ExitGroupCall

/-- After the group commits, its single task is either ready for another stage
or has already been removed by notification. -/
inductive StageReady (tid : Tid) (child : Option Tid) (k : KernelData) : Prop where
  | live (active : Active child {k with current := none}) (tables : ReleaseTables k)
      {t w} (row : k.task? tid = some t) (phase : t.phase = .exiting w)
      (robust : t.robustHead = 0) (store : w.childTidStore = none) (wait : w.wait = none)
  | removed (gone : k.task? tid = none)

private def advanceCleanup (k : KernelData) (tid : Tid) (next : Task.ExitWork) : KernelData :=
  {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none}

private theorem cleanupStage {c : Context} {tid task work}
    (selected : c.kernel.current = some tid) (found : c.kernel.task? tid = some task)
    (stage : work.stage = .cleanup) (store : work.childTidStore = none) (robust : task.robustHead = 0) :
    ∃ next, next.wait = work.wait ∧ next.childTidStore = none ∧
      (Exit.advance work (some false)).run c = .ok (.exits,{c with kernel := advanceCleanup c.kernel tid next}) := by
  have current : c.kernel.currentTask? = some task := by simp [KernelData.currentTask?,selected,found]
  cases entering : work.pfExiting with
  | false =>
    let status := ((c.kernel.process? task.process).bind (·.groupExit)).getD work.status
    refine ⟨{work with status,pfExiting := true},rfl,store,?_⟩
    simp [Exit.advance,getCurrent,selected,getCurrentTask,current,stage,store,entering,
      advanceCleanup,status,get,getThe,MonadStateOf.get,StateT.get,modifyKernel,setKernel,modify,modifyGet,
      MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,pure,StateT.pure,StateT.run,Except.bind,Except.pure]
  | true =>
    refine ⟨{work with stage := .release},rfl,store,?_⟩
    simp [Exit.advance,getCurrent,selected,getCurrentTask,current,stage,store,entering,Exit.cleanup,
      Exit.robustCleanup,robust,advanceCleanup,get,getThe,MonadStateOf.get,StateT.get,modifyKernel,setKernel,
      modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,pure,StateT.pure,
      StateT.run,Except.bind,Except.pure]

/-- Each uninterrupted exit stage succeeds for the measured child, including
descriptor release and the publication of its exit to PID 1. -/
theorem advanceStage {c : Context} {tid task work child}
    (a : Active child c.kernel) (tables : ReleaseTables c.kernel) (off : tid ≠ pid1)
    (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (robust : task.robustHead = 0)
    (store : work.childTidStore = none) (wait : work.wait = none) :
    ∃ last, (Exit.advance work (some false)).run c = .ok (.exits,last) ∧ StageReady tid child last.kernel := by
  have live {last : Context} {t w} (ran : (Exit.advance work (some false)).run c = .ok (.exits,last))
      (tables' : ReleaseTables last.kernel) (found : last.kernel.task? tid = some t)
      (exiting : t.phase = .exiting w) (head' : t.robustHead = 0) (store' : w.childTidStore = none)
      (wait' : w.wait = none) : StageReady tid child last.kernel := by
    cases a.stage sel row phase off ran with
    | active active => exact .live active tables' found exiting head' store' wait'
    | removed _ gone => exact .removed gone
  cases st : work.stage with
  | cleanup =>
    obtain ⟨next,waitEq,noStore,ran⟩ := cleanupStage sel row st store robust
    have found : (advanceCleanup c.kernel tid next).task? tid = some {task with phase := .exiting next} := by
      change (c.kernel.modifyTask tid _).task? tid = _
      simp [Procs.task?_modifyTask,row]
    exact ⟨_,ran,live ran (tables.frame rfl rfl rfl rfl) found rfl robust noStore (waitEq.trans wait)⟩
  | release =>
    let base := VM.finishExitStage c.kernel tid work .notify
    have initial : ReleaseTables base := tables.frame rfl rfl rfl rfl
    obtain ⟨u,events,released⟩ := departed_progress initial
    obtain ⟨plain,-⟩ := KernelData.releaseDepartedE_ok released
    have plain' : (VM.finishExitStage c.kernel tid work .notify).releaseDeparted [task] = .ok u := plain
    let last := {c with kernel := u, events := c.events ++ KernelData.releaseOutputs c.kernel u}
    have ran : (Exit.advance work (some false)).run c = .ok (.exits,last) := by
      rw [VM.exit_release_run _ _ _ _ _ _ _ _ _ sel row st,plain']
      rfl
    have files := release_departed_files initial released
    have found : base.task? tid = some {task with phase := .exiting {work with stage := .notify}} := by
      simp [base,VM.finishExitStage_task,row]
    have hit : last.kernel.task? tid = some {task with phase := .exiting {work with stage := .notify}} := by
      change u.tasks.get? tid = _
      simpa only [KernelData.task?,files.tasks] using found
    exact ⟨last,ran,live ran files.tables hit rfl robust store wait⟩
  | notify =>
    obtain ⟨last,ran,gone⟩ := notifyStage (clear := some false) a off sel row st
    exact ⟨last,ran,.removed gone⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
