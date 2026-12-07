import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import LinuxUserProofs.Process.SocketProjection
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.Timer

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A standalone run starts after exec. No peer can park this thread, and
the engine's allowed calls neither clone a starting task nor start exec. -/
def SoloMode : Task.Phase → Prop
  | .parked _ | .starting .. | .exec | .blocked .. => False
  | .exiting w => w.wait = none
  | _ => True

def SoloModes (k : KernelData) : Prop := ∀ id t, k.task? id = some t → SoloMode t.phase

theorem SoloModes.atLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) : SoloModes loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  intro id t row
  have only := VM.build_only exe _ launch choice tid interpreter id t row
  subst id
  change (KernelData.setTask _ tid _).task? tid = some t at row
  simp only [task?_setTask,ite_true,Option.some.injEq] at row
  subst t
  trivial

theorem SoloModes.set {k} (old : SoloModes k) (id : Tid) (new : Task) (ok : SoloMode new.phase) :
    SoloModes (k.setTask id new) := by
  intro who t row
  rw [task?_setTask] at row
  split at row
  · cases row; exact ok
  · exact old _ _ row

theorem SoloModes.modify {k} (old : SoloModes k) (id : Tid) (f : Task → Task)
    (ok : ∀ t, SoloMode t.phase → SoloMode (f t).phase) : SoloModes (k.modifyTask id f) := by
  intro who t row
  rw [task?_modifyTask] at row
  split at row
  · obtain ⟨orig,found,rfl⟩ := Option.map_eq_some_iff.mp row
    exact ok orig (old _ _ found)
  · exact old _ _ row

private theorem SoloMode.noWait {t : Task} (m : SoloMode t.phase) : t.heldWait = none := by
  cases ph : t.phase <;> simp only [SoloMode,ph] at m <;> simp [Task.heldWait,ph,m] <;> contradiction

theorem SoloModes.staged {k} (old : SoloModes k) (pid proc status members)
    (unheld : ∀ p ∈ members, p.2.heldWait = none) : SoloModes (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  change SoloModes (List.foldl _ _ members)
  apply List.foldlRecOn (motive := SoloModes)
  · exact old
  · rintro v prior ⟨id,task⟩ member
    have wait := unheld (id,task) member
    have retarget := Procs.retarget_invariant SoloModes (fun _ _ h => h.modify _ _ (fun _ ok => ok))
      v id task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' split
      all_goals dsimp only [pure]
      all_goals apply SoloModes.modify retarget; intros; exact wait

theorem SoloModes.edits {k u} (old : SoloModes k) (change : KernelFrame.RunEdits k u) : SoloModes u := by
  induction change with
  | generated frame =>
    obtain ⟨_,same | ⟨_,_,_,_,_,_,same⟩⟩ := frame.changes
    · cases same; exact old
    · cases same
      refine SoloModes.set ?_ _ _ ?_
      · exact old
      · trivial
  | repair ran =>
    unfold Attempt.repairWrite? at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := ran
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    refine SoloModes.modify ?_ _ _ ?_
    · exact old
    · intros; trivial
  | growth grown =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grown
    refine SoloModes.modify ?_ _ _ ?_
    · unfold StackGrowth.grow
      split <;> exact old
    · intros; trivial
  | syscall => exact old.set _ _ trivial
  | @groupExit k pid proc signal found ordinary =>
    apply old.staged
    intro p member
    simp only [KernelData.threadsInOrder,List.mem_mergeSort,List.mem_filter] at member
    obtain ⟨row,_⟩ := member
    exact SoloMode.noWait (old p.1 p.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row))
  | trans _ _ a b => exact b (a old)

/-- External reaping rewrites the wait target of a blocked task, if any. -/
theorem SoloModes.reap {k} (old : SoloModes k) (pid : ProcessId) : SoloModes (k.reapProcess pid) := by
  intro id t row
  change (k.reapProcess pid).tasks[id]? = some t at row
  simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at row
  obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
  have mode := old _ _ found
  split
  · rename_i ph
    simp [SoloMode,ph] at mode
  · exact mode

theorem SoloModes.network {s u id event log} (old : SoloModes s.external)
    (step : Engine.step P s (.network id event) = .next u log) : SoloModes u.external := by
  have eq := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks)
    (EngineProjection.network_view step)
  change u.external.tasks = s.external.tasks at eq
  intro who t found
  apply old who t
  change u.external.tasks.get? who = some t at found
  change s.external.tasks.get? who = some t
  rw [eq] at found
  exact found

theorem SoloModes.trigger {s u id ans log} (old : SoloModes s.external)
    (step : Engine.step P s (.trigger id ans) = .next u log) : SoloModes u.external := by
  rcases VM.engine_trigger_every P s id ans with rejected | ⟨_,_,_,_,_,_,_,accepted,_⟩
  · rw [step] at rejected; contradiction
  · obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans accepted)
    exact old

theorem SoloModes.reapStep {s u pid log} (old : SoloModes s.external)
    (step : Engine.step P s (.reapExternal pid) = .next u log) : SoloModes u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next reaped
  cases step
  unfold KernelData.reapExternal at reaped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reaped
  obtain ⟨_,_,_,_,rfl⟩ := reaped
  exact old.reap pid

end ProvableZdr.Gate.Proof.Extra.EngineReplay
