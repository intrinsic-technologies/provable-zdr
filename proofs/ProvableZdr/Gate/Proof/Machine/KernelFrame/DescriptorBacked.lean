import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorEntry
import ProvableZdr.Gate.Proof.Machine.ChildInstall
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Every installed descriptor names a present open-file description. This includes tables
temporarily detached from a task during exec and exit. -/
def AllEntriesBacked (k : KernelData) : Prop :=
  ∀ id table, k.fileTable? id = some table → ∀ fd e, table.descriptors.get? fd = some e →
    (k.openFiles.openFiles.get? e.openFileId).isSome = true

namespace AllEntriesBacked
variable {k u : KernelData}

theorem of_rows (h : AllEntriesBacked k) (sub : TablesKept k u) (kept : EntriesKept k u) : AllEntriesBacked u := by
  intro id table tab fd e slot
  obtain ⟨old, was, prev⟩ := sub id table tab
  have source := prev fd e slot
  obtain ⟨_, _, _, file⟩ := kept id fd e ⟨old, was, source, h id old was fd e source⟩
  exact file

theorem of_tables (h : AllEntriesBacked k) (sub : TablesKept k u) (files : u.openFiles = k.openFiles := by rfl) :
    AllEntriesBacked u := by
  intro id table tab fd e slot
  obtain ⟨old, was, prev⟩ := sub id table tab
  exact files ▸ h id old was fd e (prev fd e slot)

theorem same (h : AllEntriesBacked k) (tables : u.fileTables = k.fileTables := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) : AllEntriesBacked u :=
  h.of_tables (.of_eq tables) files

theorem grow (h : AllEntriesBacked k) (id a n perm kind) : AllEntriesBacked (StackGrowth.grow k id a n perm kind) := by
  unfold StackGrowth.grow
  split <;> exact h.same

theorem edit (h : AllEntriesBacked k) (id : FileTableId) (f : FileTable → FileTable)
    («slots» : ∀ t, k.fileTable? id = some t → ∀ fd e, (f t).descriptors.get? fd = some e →
      (k.openFiles.openFiles.get? e.openFileId).isSome = true) : AllEntriesBacked (k.modifyFileTable id f) := by
  intro key table got fd e slot
  rw [fileTable?_modifyFileTable] at got
  split at got
  · subst key
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    exact «slots» old was fd e slot
  · exact h key table got fd e slot

theorem erase (h : AllEntriesBacked k) (id fd) : AllEntriesBacked (k.modifyFileTable id (·.erase fd)) := by
  apply h.edit
  intro t tab n e slot
  simp only [FileTable.erase, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at slot
  split at slot <;> first | contradiction | exact h _ _ tab n e slot

theorem abandon (h : AllEntriesBacked k) {id table fd}
    (found : (k.fileTable? id).bind (·.abandonReservation fd) = some table) :
    AllEntriesBacked (k.modifyFileTable id (fun _ => table)) := by
  apply h.edit
  intro old tab n e slot
  rw [tab, Option.bind_some] at found
  unfold FileTable.abandonReservation at found
  split at found <;> first | contradiction | cases found; exact h id old tab n e slot

theorem capacity (h : AllEntriesBacked k) (id fd) : AllEntriesBacked (k.modifyFileTable id (·.retainCapacity fd)) :=
  h.edit id _ (fun t tab n e slot => h id t tab n e slot)

theorem insert (h : AllEntriesBacked k) (id fd e) (file : (k.openFiles.openFiles.get? e.openFileId).isSome = true) :
    AllEntriesBacked (k.modifyFileTable id (·.insert fd e)) := by
  apply h.edit
  intro t tab n old slot
  rw [descriptors_insert] at slot
  split at slot <;> first | cases slot; exact file | exact h id t tab n old slot

theorem install (h : AllEntriesBacked k) (id fd f flag) : AllEntriesBacked (k.installOpenFile id fd f flag) := by
  let m := {k with openFiles.openFiles := k.openFiles.openFiles.insert k.freshOpenFile f}
  have extend : AllEntriesBacked m := by
    intro key table got n e slot
    change ((k.openFiles.openFiles.insert k.freshOpenFile f)[e.openFileId]?).isSome = true
    rw [Std.TreeMap.getElem?_insert]; split <;> first | rfl | exact h key table got n e slot
  exact extend.insert id fd ⟨k.freshOpenFile,flag⟩ (by change ((k.openFiles.openFiles.insert k.freshOpenFile f)[k.freshOpenFile]?).isSome = true; simp)

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem eraseTable (h : AllEntriesBacked k) (id ft sp fs) (choice : ft = k.fileTables ∨ ft = k.fileTables.erase id) :
    AllEntriesBacked {k with spaces := sp, fileTables := ft, fsContexts := fs} := by
  rcases choice with rfl | rfl
  · exact h.same
  · intro key table got n e slot
    change (k.fileTables.erase id)[key]? = some table at got
    rw [Std.TreeMap.getElem?_erase] at got
    split at got <;> first | contradiction | exact h key table got n e slot

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem copyTable (h : AllEntriesBacked k) {source dest parent copy}
    (old : k.fileTable? source = some parent) (tables : u.fileTables = k.fileTables.insert dest copy)
    (files : u.openFiles = k.openFiles) (fromParent : ∀ fd e, copy.descriptors.get? fd = some e →
      parent.descriptors.get? fd = some e) : AllEntriesBacked u := by
  intro key table got fd e slot
  simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
  rw [files]
  split at got
  · cases got; exact h _ _ old fd e (fromParent fd e slot)
  · exact h _ _ got fd e slot

end AllEntriesBacked
end ProvableZdr.Gate.Proof.KernelFrame
