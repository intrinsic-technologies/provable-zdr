import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorEntry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Released

/-- Release leaves each other descriptor table intact and keeps every description it resolves. -/
structure RetainedTable (k u : KernelData) (id : FileTableId) : Prop where
  table : u.fileTable? id = k.fileTable? id
  entries : ∀ fd e, TableEntry k id fd e → TableEntry u id fd e

private structure TableRelease (k u : KernelData) (id : FileTableId) extends RetainedTable k u id : Prop where
  free : VM.NoKvm u
  sockets : OnlyVsockSockets u

namespace TableRelease

private theorem copy {k g u : KernelData} {id} (h : TableRelease k g id)
    (lookup : u.fileTable? id = g.fileTable? id)
    (files : u.openFiles = g.openFiles := by rfl)
    (free : VM.NoKvm u := by exact ⟨h.free.files, h.free.vms⟩)
    (sockets : OnlyVsockSockets u := by exact h.sockets) : TableRelease k u id := by
  refine ⟨⟨lookup.trans h.table, ?_⟩, free, sockets⟩
  intro fd e old
  obtain ⟨table, tab, slot, opened⟩ := h.entries fd e old
  exact ⟨table, lookup.trans tab, slot, files ▸ opened⟩

private theorem release {k g u : KernelData} {id fd es} (h : TableRelease k g id)
    (ran : g.releaseOpenFileE fd = .ok (u, es)) : TableRelease k u id := by
  obtain ⟨free, socks⟩ := release_file_devices h.free h.sockets ran
  have tables := (Quiet.releaseOpenFile h.sockets ran).tables
  exact ⟨⟨by simpa only [KernelData.fileTable?, tables] using h.table,
    fun n e old => EntriesKept.releaseOpenFile h.free h.sockets ran id n e (h.entries n e old)⟩,
    free, socks⟩

end TableRelease

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem release_other_table {k u : KernelData} {task : Task} {id es}
    (free : VM.NoKvm k) (sockets : OnlyVsockSockets k) (other : task.fileTable ≠ id)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : RetainedTable k u id := by
  have cmp : compare task.fileTable id ≠ .eq := fun eq => other (Std.LawfulEqCmp.eq_of_compare eq)
  let A (v : KernelData) := TableRelease k v id
  have post : ReleaseAfter A := by
    constructor
    · rintro g fd h ⟨v, es⟩ one
      rw [KernelData.releaseOpenFileCheckedE_eq] at one
      split at one <;> first | contradiction | exact h.release one
    · rintro g fd h ⟨v, es⟩ one
      exact h.release one
    · intro g h time last eq
      rcases eq with rfl | rfl <;> exact h.copy rfl
  have pre : ReleaseBefore task A := by
    refine ⟨?_, post.checked⟩
    intro g h f
    apply h.copy
    simp only [KernelData.fileTable?, KernelData.modifyFileTable,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify, cmp, ↓reduceIte]
  have initial : A k := ⟨⟨rfl, fun _ _ held => held⟩, free, sockets⟩
  apply (release_table_fold pre post initial (fun h sp ft fs _ tables _ _ => ?_) ran).toRetainedTable
  apply h.copy
  rcases tables with rfl | ⟨rfl, _⟩
  · rfl
  · simp only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase,
      cmp, ↓reduceIte]

end ProvableZdr.Gate.Proof.KernelFrame
