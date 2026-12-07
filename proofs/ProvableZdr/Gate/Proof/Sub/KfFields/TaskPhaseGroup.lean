import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.PhaseFrame

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Sub.ChildExecPath

/-- Every task other than the named actor is inactive. -/
def Peers (id : Tid) (k : KernelData) : Prop :=
  ∀ q, q ≠ id → ∀ t, k.task? q = some t → Allowed none q t.phase

theorem Rows.peers {k id} (old : Rows (some id) k) : Peers id k := by
  intro q away t found
  have held := old q t found
  cases ph : t.phase <;> simp_all [Allowed]

theorem Peers.rows {id k owner} (peers : Peers id k)
    (actor : ∀ t, k.task? id = some t → Allowed owner id t.phase) : Rows owner k := by
  intro q t found
  by_cases same : q = id
  · subst q; exact actor _ found
  · have held := peers q same t found
    cases ph : t.phase <;> simp_all [Allowed]

theorem allowed_of_exit {owner id} {t : Task} {work} (exit : t.exitWork = some work) :
    Allowed owner id t.phase := by
  cases ph : t.phase <;> simp [Task.exitWork, ph, Allowed] at *

theorem Peers.phaseFrame {k u id} (peers : Peers id k) (frame : PhaseFrame k u) : Peers id u := by
  intro q away t found
  cases work : t.exitWork with
  | some w => exact allowed_of_exit work
  | none =>
    obtain ⟨a, row, phase⟩ := frame q t found work
    exact phase ▸ peers q away a row

theorem Rows.phaseFrame {k u owner} (rows : Rows owner k) (frame : PhaseFrame k u) : Rows owner u := by
  intro q t found
  cases work : t.exitWork with
  | some w => exact allowed_of_exit work
  | none =>
    obtain ⟨a, row, phase⟩ := frame q t found work
    exact phase ▸ rows q a row

/-- Once beginThread visits a live member, every surviving row for its TID is
in exit work. Later beginThread operations can only retain it or stage exit again. -/
private theorem member_dead {k : KernelData} {id : Tid} {t : Task} {status}
    (live : t.exitWork = none) :
    ∀ v, (Exit.beginThread k id t status false).task? id = some v → v.exitWork ≠ none := by
  intro v hit
  simp only [Exit.beginThread, live, Option.isSome_none, Bool.false_eq_true, ite_false, Id.run] at hit
  repeat' split at hit
  all_goals
    change (_root_.LinuxUser.KernelData.modifyTask _ id _).task? id = some v at hit
    rw [task?_modifyTask, ite_eq_left rfl] at hit
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hit
    intro h; cases h

private theorem group_dead {k : KernelData} {id t proc} (status : ExitStatus)
    (found : k.task? id = some t) :
    ∀ v, (VM.startGroupExitMembers k t.process proc status (k.threadsInOrder t.process)).task? id =
      some v → v.exitWork ≠ none := by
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

/-- Fatal delivery consumes the actor's live or trapped row before the
scheduler sees an idle CPU. -/
theorem fatal {id k t proc} (peers : Peers id k) (found : k.task? id = some t) (status : ExitStatus) :
    Rows none (VM.startGroupExitMembers k t.process proc status (k.threadsInOrder t.process)) := by
  apply (peers.phaseFrame (PhaseFrame.groupExit _ _ _ _ _)).rows
  intro v hit
  cases exit : v.exitWork with
  | some w => exact allowed_of_exit exit
  | none => exact (group_dead status found v hit exit).elim

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
