import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryReap
import ProvableZdr.Gate.Proof.MachineProcsSleep

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def afterReap (pid : ProcessId) (t : Task) : Task :=
  match t.phase with
  | .blocked entry (.child (.pid wanted) address usage) =>
    if wanted == pid.leaderTid then {t with phase := .blocked entry (.child .stalePid address usage)} else t
  | _ => t

private theorem reap_task (k : KernelData) (pid key) :
    (k.reapProcess pid).task? key = (k.task? key).map (afterReap pid) := by
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  rfl

/-- Auto-reaping an idle child retains the parent's row, including when an
exact-PID wait must be turned into a stale-PID wait. -/
theorem reap_zombie {k : KernelData} {child pid zombie t} (old : Facts k child)
    (idle : k.current = none) (init : k.task? pid1 = some t) (found : k.process? pid = some zombie)
    (dead : zombie.exitStatus.isSome = true) (other : pid ≠ .namespaceInit) :
    Facts (k.reapProcess pid) child := by
  let erased := {k with processes := k.processes.erase pid}
  have erasedFacts : Facts erased child := Retry.erase_zombie old found dead other
  have domain := domain_of_child_group (id := pid.leaderTid) old
    (fun eq => other (congrArg Tid.toProcessId eq)) found
  have gone := ProcessDomain.departed old.tasks old.groups found dead
  have absent {key} (off : pid1 ≠ key) : k.task? key = none := by
    cases row : k.task? key with
    | none => rfl
    | some task =>
      have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
      rcases domain.task key mem with me | childKey
      · exact (off me.symm).elim
      · exact (gone ((Option.some.inj childKey) ▸ mem)).elim
  have finish (before : KernelData) (f : Facts before child)
      (rows : ∀ key, (k.reapProcess pid).task? key = before.task? key)
      (same : {before with tasks := (k.reapProcess pid).tasks, time := (k.reapProcess pid).time} =
        k.reapProcess pid) : Facts (k.reapProcess pid) child := by
    have table := f.of_rows (k.reapProcess pid).tasks (fun q => congrArg (Option.map rowView) (rows q))
      (fun e hit => by
        change ((k.reapProcess pid).task? pid1).bind _ = _ at hit
        rwa [rows] at hit)
    rw [← same]
    exact (MemoryFrame.update _ _ _ rfl).holds table
  by_cases unchanged : afterReap pid t = t
  · refine finish erased erasedFacts (fun key => ?_) rfl
    rw [reap_task]
    by_cases here : pid1 = key
    · subst key; change (k.task? pid1).map _ = k.task? pid1
      rw [init, Option.map_some, unchanged]
    · change (k.task? key).map _ = k.task? key
      rw [absent here]; rfl
  · have changed : ∃ e addr usage, t.phase = .blocked e (.child (.pid pid.leaderTid) addr usage) ∧
        afterReap pid t = {t with phase := .blocked e (.child .stalePid addr usage)} := by
      unfold afterReap at unchanged ⊢
      split at unchanged <;> try contradiction
      rename_i entry wanted address usage ph
      split at unchanged <;> try contradiction
      rename_i yes
      have eq := beq_iff_eq.mp yes
      subst wanted
      exact ⟨entry, address, usage, ph, by simp [ph]⟩
    obtain ⟨e, addr, usage, phase, after⟩ := changed
    let updated := erased.setTask pid1 {t with phase := .blocked e (.child .stalePid addr usage)}
    have updatedFacts : Facts updated child :=
      offcurrent_phase erasedFacts init (by change k.current ≠ some pid1; rw [idle]; nofun)
        (phase ▸ .blocked e (.child (.pid pid.leaderTid) addr usage) rfl trivial)
        (.blocked e (.child .stalePid addr usage) rfl trivial)
    refine finish updated updatedFacts (fun key => ?_) rfl
    rw [reap_task]
    change (k.task? key).map _ = (erased.setTask pid1 _).task? key
    rw [task?_setTask]
    split
    · rename_i here
      subst key
      rw [init, Option.map_some, after]
    · rename_i off
      change (k.task? key).map _ = k.task? key
      rw [absent off]; rfl

end ProvableZdr.Gate.Proof.Procs
