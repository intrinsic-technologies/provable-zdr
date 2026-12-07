import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadSwitch
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

theorem StoredRows.tables {s tid k u} (old : StoredRows s tid k) (tasks : u.tasks = k.tasks) :
    StoredRows s tid u := (PhaseFrame.tables tasks).stored old

theorem StoredRows.reap {s tid k} (old : StoredRows s tid k) (pid : ProcessId) :
    StoredRows s tid (k.reapProcess pid) := by
  intro t hit
  simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at hit
  obtain ⟨b,was,rfl⟩ := Option.map_eq_some_iff.mp hit
  have prior := old b (by simpa only [KernelData.task?,Std.TreeMap.get?_eq_getElem?] using was)
  split <;> first | exact prior | skip
  rename_i entry target address usage phase
  rw [phase] at prior
  split <;> first | exact prior | simpa only [phase] using prior

/-- While the parent runs a kernel body, it may relinquish the CPU.
Only the selected task can be replaced by a blocking or returning operation. -/
structure ParentTaskRows (s : KernelState) (tid : Tid) (k : KernelData) : Prop where
  rows : StoredRows s tid k
  away : k.current ≠ some tid

namespace ParentTaskRows
theorem tables {s tid k u} (h : ParentTaskRows s tid k) (tasks : u.tasks = k.tasks := by rfl)
    (current : u.current = k.current := by rfl) : ParentTaskRows s tid u :=
  ⟨h.rows.tables tasks, current ▸ h.away⟩

theorem selected {s tid k i} (h : ParentTaskRows s tid k) (sel : k.current = some i) (a : Task) :
    ParentTaskRows s tid (k.setTask i a) :=
  ⟨h.rows.set _ (fun eq => (h.away (eq ▸ sel)).elim),h.away⟩

instance (s : KernelState) (tid : Tid) : KfFields.RetryWalk.BodyProperty (ParentTaskRows s tid) where
  tables h tasks _ _ _ _ _ _ current := h.tables tasks current
  task h _ _ _ _ selected := h.selected selected _
  stores h edit := by cases Procs.MemoryFrame.of_stores edit; exact h.tables
  queue id info h := ⟨(PhaseFrame.modify _ id (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ _ => rfl)).stored h.rows,h.away⟩
  fatal pid proc status members h := ⟨(PhaseFrame.groupExit _ pid proc status members).stored h.rows,nofun⟩
  reap pid _ _ h := ⟨h.rows.reap pid,h.away⟩
  grow upper h := by unfold StackGrowth.grow; split <;> exact h.tables

end ParentTaskRows
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
