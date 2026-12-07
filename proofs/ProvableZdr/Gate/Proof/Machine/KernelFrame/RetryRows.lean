import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Machine.ChildResume

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Reaping retires a PID-specific wait. Other wait reasons retain their contents. -/
inductive WaitChange : Wait → Wait → Prop where
  | same (w) : WaitChange w w
  | reaped (pid addr usage) : WaitChange (.child (.pid pid) addr usage) (.child .stalePid addr usage)

theorem WaitChange.trans {a b c} (h : WaitChange a b) (j : WaitChange b c) : WaitChange a c := by
  cases h with
  | same => exact j
  | reaped => cases j; apply WaitChange.reaped

/-- A retry may replace its own wait. Surviving waits of other tasks have the same
saved entry and retain their reason up to PID retirement. Descriptor tables are exact. -/
structure RetryRows (tid : Tid) (k u : KernelData) : Prop where
  tables : u.fileTables = k.fileTables
  waits : ∀ id e w, id ≠ tid → Coverage.WaitingAt u id e w →
    ∃ old, Coverage.WaitingAt k id e old ∧ WaitChange old w

namespace RetryRows

theorem trans {tid k m u} (a : RetryRows tid k m) (b : RetryRows tid m u) : RetryRows tid k u := by
  refine ⟨b.tables.trans a.tables, ?_⟩
  intro id e w other found
  obtain ⟨prev, before, ch⟩ := b.waits id e w other found
  obtain ⟨first, was, ch'⟩ := a.waits id e prev other before
  exact ⟨first, was, ch'.trans ch⟩

theorem kept {k u} (tid : Tid) (tables : u.fileTables = k.fileTables) (waits : Coverage.WaitsKept k u) :
    RetryRows tid k u := ⟨tables, fun id e w _ found => ⟨w, waits id e w found, .same w⟩⟩

theorem same {k u : KernelData} (tid : Tid) (tasks : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) : RetryRows tid k u :=
  kept tid tables (.same tasks)

theorem set (k : KernelData) (tid : Tid) (t : Task) : RetryRows tid k (k.setTask tid t) := by
  refine ⟨rfl, ?_⟩
  rintro id e w other ⟨b, row, blocked⟩
  rw [task?_setTask, ite_eq_right (Ne.symm other)] at row
  exact ⟨w, ⟨b, row, blocked⟩, .same w⟩

theorem reap (k : KernelData) (tid : Tid) (pid : ProcessId) : RetryRows tid k (k.reapProcess pid) := by
  refine ⟨rfl, ?_⟩
  rintro id e w other ⟨t, row, phase⟩
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map] at row
  obtain ⟨b, was, rfl⟩ := Option.map_eq_some_iff.mp row
  split at phase
  · rename_i entry wanted addr usage before
    split at phase
    · cases phase
      exact ⟨_, ⟨b, was, before⟩, .reaped ..⟩
    · exact ⟨_, ⟨b, was, phase⟩, .same _⟩
  · exact ⟨_, ⟨b, was, phase⟩, .same _⟩

end RetryRows
end ProvableZdr.Gate.Proof.KernelFrame
