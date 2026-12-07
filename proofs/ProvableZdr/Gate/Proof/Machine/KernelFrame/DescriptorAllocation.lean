import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates
import ProvableZdr.Gate.Proof.Machine.ChildPipe

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A descriptor allocation keeps every source entry outside the tables or slots it installs. -/
structure AllocationRows (keep : FileTableId → Prop) (k u : KernelData) : Prop where
  current : u.current = k.current
  tasks : u.tasks = k.tasks
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  entries : ∀ id, keep id → ∀ fd e, TableEntry k id fd e → TableEntry u id fd e

namespace AllocationRows

theorem same {keep} {k u : KernelData} (current : u.current = k.current := by rfl)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (files : u.openFiles = k.openFiles := by rfl) :
    AllocationRows keep k u :=
  ⟨current, tasks, fun _ => by simp only [KernelData.space?, spaces], fun _ _ => EntriesKept.same tables files _⟩

theorem refl (keep) (k : KernelData) : AllocationRows keep k k := same

theorem trans {keep k m u} (a : AllocationRows keep k m) (b : AllocationRows keep m u) : AllocationRows keep k u :=
  ⟨b.current.trans a.current, b.tasks.trans a.tasks, fun id => (b.exe id).trans (a.exe id),
    fun id p fd e h => b.entries id p fd e (a.entries id p fd e h)⟩

theorem grow {keep k m} (h : AllocationRows keep k m) (id addr n perm kind) :
    AllocationRows keep k (StackGrowth.grow m id addr n perm kind) := by
  have q := Quiet.grow m id addr n perm kind
  apply h.trans
  refine ⟨q.current, q.tasks, q.exe, ?_⟩
  unfold StackGrowth.grow
  split <;> exact fun _ _ => EntriesKept.same rfl rfl _

theorem engine {keep s u} (rows : AllocationRows keep s.external u)
    (protected_ : ∀ id t, id ≠ pid1 → s.external.task? id = some t → childExecutable s id = some 4 → keep t.fileTable)
    (exec : Tid → Prop) : EngineDescriptorFrame s u exec := by
  intro id t off now active image
  have before : s.external.task? id = some t := by simpa only [KernelData.task?, rows.tasks] using now
  have cls := childExecutable_of_task (s := s) (u := {s with external := u}) rows.exe now before rfl
  have old := cls.symm.trans image
  refine .inl ⟨⟨t, before, active, old⟩, ?_⟩
  intro fd _ e src
  obtain ⟨v, was, slot⟩ := resolved_iff.mp src
  cases Option.some.inj (before.symm.trans was)
  exact resolved_iff.mpr ⟨t, now, rows.entries _ (protected_ _ _ off before old) fd e slot⟩

theorem install_entry {k : KernelData} {owner id fd n e} (opened : OpenFile) (cloexec : Bool)
    (other : id ≠ owner ∨ fd ≠ n) (old : TableEntry k id fd e) :
    TableEntry (k.installOpenFile owner n opened cloexec) id fd e := by
  obtain ⟨table, tab, slot, file⟩ := old
  have present : ((k.installOpenFile owner n opened cloexec).openFiles.openFiles.get? e.openFileId).isSome = true := by
    rw [openFiles_installOpenFile]; split <;> first | rfl | exact file
  by_cases eq : id = owner
  · subst id
    refine ⟨table.insert n ⟨k.freshOpenFile, cloexec⟩, ?_, ?_, present⟩
    · change (k.modifyFileTable owner _).fileTable? owner = _
      rw [fileTable?_modifyFileTable, ite_eq_left rfl, tab]; rfl
    · simpa only [descriptors_insert, ite_eq_right (other.resolve_left (fun h => h rfl))] using slot
  · refine ⟨table, ?_, slot, present⟩
    change (k.modifyFileTable owner _).fileTable? id = _
    simpa only [fileTable?_modifyFileTable, ite_eq_right eq] using tab

theorem other_install {owner k} (fd f flag) :
    AllocationRows (· ≠ owner) k (k.installOpenFile owner fd f flag) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ other _ _ old => install_entry f flag (.inl other) old⟩

end AllocationRows
end ProvableZdr.Gate.Proof.KernelFrame
