import ProvableZdr.Gate.Proof.MachineProcsRseq
import LinuxUserProofs.VM.Schedule

/-! The process field across a scheduler decision that selects another task. -/

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Selecting an existing task that is not blocked, and is in `exec` only as its group's
single thread, keeps the process field. No syscall is pending for it. -/
theorem Facts.select {k : KernelData} {child : Option Tid} {t : Tid} {target : Task}
    (old : Facts k child) (found : k.task? t = some target)
    (kind : ∀ entry wait, target.phase ≠ .blocked entry wait)
    (exec : target.phase = .exec → k.onlyThread t target.process = true)
    (idle : target.phase.syscallEntry? = none) :
    Facts {k with current := some t} child := by
  let u : KernelData := {k with current := some t}
  have member : k.tasks.contains t = true :=
    Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
  refine ⟨old.domain.of_domains (u := u) (fun _ m => m) (fun _ m => m),?_,?_,?_,
    old.parents.of_processes (u := u) rfl,old.leaders.of_tables (u := u) rfl,old.noNotification,old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩
  · have valid := old.tasks
    change u.tasksValid = true
    unfold KernelData.tasksValid KernelData.currentTask? at valid ⊢
    simp only [Bool.and_eq_true] at valid ⊢
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,valid.1.2⟩,valid.2⟩
    · exact member
    · change ((k.task? t).all fun task => !(task.phase matches .blocked _ _)) = true
      rw [found]
      simp only [Option.all_some]
      cases phase : target.phase <;> first | rfl | exact absurd phase (kind _ _)
    · change ((k.task? t).all fun task => task.phase != .exec || k.onlyThread t task.process) = true
      rw [found]
      by_cases isExec : target.phase = .exec
      · simp [exec isExec]
      · simp [isExec]
  · have valid := old.groups
    change u.processesValid = true
    unfold KernelData.processesValid at valid ⊢
    simp only [Bool.and_eq_true] at valid ⊢
    refine ⟨⟨⟨valid.1.1.1,valid.1.1.2⟩,?_⟩,valid.2⟩
    change (k.notifyingChild.all _) = true
    rw [old.noNotification]
    rfl
  · intro call _ _
    have selected : some t = some pid1 := call.selected
    cases selected
    have lookup : k.task? pid1 = some call.task := Option.get_mem call.present
    cases Option.some.inj (found.symm.trans lookup)
    have saved : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    exact absurd (idle.symm.trans saved) (by simp)

end ProvableZdr.Gate.Proof.Procs
