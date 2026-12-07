import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadRows
import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra KernelFrame

/-- A surviving task has the same user context or kernel entry across the
default signal scan. A task sent into group exit can lose its context. -/
def PhaseFrame (k u : KernelData) : Prop :=
  ∀ id t, u.task? id = some t → t.exitWork = none → ∃ old, k.task? id = some old ∧ t.phase = old.phase

namespace PhaseFrame
theorem tables {k u : KernelData} (tasks : u.tasks = k.tasks) : PhaseFrame k u :=
  fun _ t h _ => ⟨t,by simpa only [KernelData.task?,tasks] using h,rfl⟩

theorem trans {k m u} (first : PhaseFrame k m) (last : PhaseFrame m u) : PhaseFrame k u := by
  intro id t found alive
  obtain ⟨mid,hit,eq⟩ := last id t found alive
  obtain ⟨old,was,prior⟩ := first id mid hit (by simpa only [Task.exitWork,←eq] using alive)
  exact ⟨old,was,eq.trans prior⟩

theorem set {k : KernelData} {id t} (found : k.task? id = some t) (new : Task)
    (phase : new.exitWork = none → new.phase = t.phase) : PhaseFrame k (k.setTask id new) := by
  intro who now hit alive
  rw [task?_setTask] at hit
  split at hit
  · subst who; cases hit; exact ⟨_,found,phase alive⟩
  · exact ⟨now,hit,rfl⟩

theorem modify (k : KernelData) (id : Tid) (f : Task → Task) (phase : ∀ t, (f t).exitWork = none → (f t).phase = t.phase) :
    PhaseFrame k (k.modifyTask id f) := by
  intro who now hit alive
  rw [task?_modifyTask] at hit
  split at hit
  · subst who
    obtain ⟨t,was,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨t,was,phase t alive⟩
  · exact ⟨now,hit,rfl⟩

theorem beginThread (k : KernelData) (id : Tid) (t : Task) (status : ExitStatus) :
    PhaseFrame k (Syscalls.Exit.beginThread k id t status false) := by
  have retarget := Procs.retarget_invariant (PhaseFrame k)
    (fun u who before => before.trans (modify u who _ (fun _ _ => rfl)))
    k id t (~~~t.blockedSignals) (tables rfl)
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact tables rfl
  · have marked (w : Task.ExitWork) := retarget.trans (modify _ id
        (fun t => Rseq.clear {t with phase := .exiting w, pendingSignals := []}) (fun _ alive => by cases alive))
    repeat' split
    all_goals first | exact marked _ | exact (marked _).trans (tables rfl)

theorem groupExit (k : KernelData) (pid : ProcessId) (p : Process) (status : ExitStatus) (xs : List (Tid × Task)) :
    PhaseFrame k (VM.startGroupExitMembers k pid p status xs) := by
  have fold (code : ExitStatus) (xs : List (Tid × Task)) (u : KernelData) :
      PhaseFrame u (xs.foldl (fun v (id,t) => Syscalls.Exit.beginThread v id t code false) u) := by
    induction xs generalizing u with
    | nil => exact tables rfl
    | cons item rest ih => exact (beginThread u item.1 item.2 code).trans (ih _)
  unfold VM.startGroupExitMembers
  dsimp only
  let prepared := {k with pendingExecs := k.pendingExecs.filter fun t _ => !(k.task? t).any (fun (member : Task) => member.process == pid)}
  let code := p.groupExit.getD status
  let marked := prepared.modifyProcess pid fun g => {g with groupExit := some code}
  have staged := (show PhaseFrame k marked from tables rfl).trans (fold code xs marked)
  exact staged.trans (tables rfl)

theorem scan {k u} (steps : Scan k u) : PhaseFrame k u ∧ (u.current = k.current ∨ u.current = none) := by
  induction steps with
  | refl => exact ⟨tables rfl,.inl rfl⟩
  | clearWake => exact ⟨modify _ _ _ (fun _ _ => rfl),.inl rfl⟩
  | @dequeue k id t _ row info =>
    unfold Files.dequeueSignal
    split
    · refine ⟨?_,.inl rfl⟩
      apply (set row {t with pendingSignals := t.pendingSignals.erase info} (fun _ => rfl)).trans
      apply modify; intros; rfl
    · refine ⟨?_,.inl rfl⟩
      apply (show PhaseFrame k (k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}) from tables rfl).trans
      apply modify; intros; rfl
  | fatal ready ran =>
    obtain ⟨p,_,_,eq⟩ := KernelFrame.fatal_group ready ran
    rw [eq]
    exact ⟨groupExit _ _ _ _ _,.inr rfl⟩
  | trans _ _ ih last =>
    refine ⟨ih.1.trans last.1,?_⟩
    rcases last.2 with cur | none
    · rw [cur]; exact ih.2
    · exact .inr none

theorem stored {s tid k u} (frame : PhaseFrame k u) (old : StoredRows s tid k) : StoredRows s tid u := by
  intro t hit
  cases alive : t.exitWork with
  | none =>
    obtain ⟨prior,found,phase⟩ := frame _ _ hit alive
    exact phase ▸ old _ found
  | some work =>
    cases ph : t.phase <;> simp [Task.exitWork,ph] at alive <;> trivial

end PhaseFrame
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
