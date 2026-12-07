import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorEntry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.RetryRows

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

structure DescriptorRetryRows (actor : Tid) (k u : KernelData) : Prop where
  passive : RetryRows actor k u
  entries : EntriesKept k u
  live : ∀ id t, id ≠ actor → u.task? id = some t → t.exitWork = none →
    ∃ old, k.task? id = some old ∧ old.exitWork = none

namespace DescriptorRetryRows

theorem same {k u : KernelData} (actor : Tid) (tasks : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (entries : EntriesKept k u := by exact .same) :
    DescriptorRetryRows actor k u :=
  ⟨RetryRows.same actor tasks tables, entries, fun _ t _ hit phase =>
    ⟨t, by simpa only [KernelData.task?, tasks] using hit, phase⟩⟩

theorem refl (actor : Tid) (k : KernelData) : DescriptorRetryRows actor k k := same actor

theorem trans {actor k m u} (a : DescriptorRetryRows actor k m) (b : DescriptorRetryRows actor m u) :
    DescriptorRetryRows actor k u := by
  refine ⟨a.passive.trans b.passive, a.entries.trans b.entries, ?_⟩
  intro id t other found phase
  obtain ⟨mid, hit, ph⟩ := b.live id t other found phase
  exact a.live id mid other hit ph

theorem set (k : KernelData) (actor : Tid) (t : Task) :
    DescriptorRetryRows actor k (k.setTask actor t) := by
  refine ⟨RetryRows.set k actor t, .same, ?_⟩
  intro id old ne found phase
  exact ⟨old, by simpa only [task?_setTask, ite_eq_right (Ne.symm ne)] using found, phase⟩

theorem reap (k : KernelData) (actor : Tid) (pid : ProcessId) :
    DescriptorRetryRows actor k (k.reapProcess pid) := by
  refine ⟨RetryRows.reap k actor pid, .same, ?_⟩
  intro id t _ found active
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map] at found
  obtain ⟨old, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨old, hit, ?_⟩
  cases ph : old.phase <;> first | rfl | simpa [ph, Task.exitWork] using active

theorem of_schedule {k u : KernelData} (actor) (rows : ScheduleRows.Kept k u) :
    DescriptorRetryRows actor k u := by
  refine ⟨RetryRows.kept actor rows.tables rows.waits, .same rows.tables rows.opened, ?_⟩
  intro id t _ hit active
  obtain ⟨old, was, keep⟩ := rows.queues.tasks id t hit
  exact ⟨old, was, (keep active).1⟩

theorem modifyPhaseKept (k : KernelData) (actor id : Tid) (f : Task → Task)
    (phase : ∀ t, (f t).phase = t.phase) : DescriptorRetryRows actor k (k.modifyTask id f) := by
  refine ⟨RetryRows.kept actor rfl (.modifyTask _ _ _ (fun t e w h => (phase t) ▸ h)), .same, ?_⟩
  intro j t _ hit active
  rw [task?_modifyTask] at hit
  split at hit
  · rename_i same
    subst j
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨old, was, by simpa only [Task.exitWork, phase] using active⟩
  · exact ⟨t, hit, active⟩

end DescriptorRetryRows
end ProvableZdr.Gate.Proof.KernelFrame
