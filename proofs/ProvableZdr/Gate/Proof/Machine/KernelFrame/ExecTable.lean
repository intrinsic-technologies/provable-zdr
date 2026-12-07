import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedRelease

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The installing task has exactly the old slots permitted through exec. Every surviving
slot that named a present open description still resolves to the same open-file ID. -/
def ExecTable (k u : KernelData) (tid : Tid) (oldId : FileTableId) : Prop :=
  ∀ old, k.fileTable? oldId = some old → ∃ fresh table,
    u.task? tid = some fresh ∧ u.fileTable? fresh.fileTable = some table ∧
    table.descriptors = old.closeOnExec.descriptors ∧
    ∀ fd e, table.descriptors.get? fd = some e →
      (k.openFiles.openFiles.get? e.openFileId).isSome = true →
      (u.openFiles.openFiles.get? e.openFileId).isSome = true

def ExecEffect (k : KernelData) (tid : Tid) (id : FileTableId) (out : Syscalls.Outcome)
    (u : KernelData) : Prop :=
  ∀ ip sp, out = .executes ip sp → ExecTable k u tid id

theorem ExecEffect.source {k m u : KernelData} {tid id out}
    (effect : ExecEffect m tid id out u) (tables : m.fileTables = k.fileTables)
    (files : m.openFiles = k.openFiles) : ExecEffect k tid id out u := by
  intro ip sp succeeded old tab
  obtain ⟨fresh, table, got, held, shape, resolved⟩ := effect ip sp succeeded old
    (by simpa only [KernelData.fileTable?, tables] using tab)
  exact ⟨fresh, table, got, held, shape, fun fd e slot opened => resolved fd e slot (files ▸ opened)⟩

/-- A refused exec returns under the caller's existing table. The open-file table has
also survived intact, including after stack-growth retries. -/
structure ExecDispatch (k : KernelData) (tid : Tid) (id : FileTableId) (out : Syscalls.Outcome)
    (u : KernelData) : Prop where
  installed : ExecEffect k tid id out u
  refused : ∀ value, out = .returns value → (u.task? tid).map Task.fileTable = some id ∧
    u.fileTables = k.fileTables ∧ u.openFiles = k.openFiles
  backed : AllEntriesBacked k → AllEntriesBacked u

theorem ExecDispatch.source {k m u : KernelData} {tid id out}
    (r : ExecDispatch m tid id out u) (tables : m.fileTables = k.fileTables)
    (files : m.openFiles = k.openFiles) : ExecDispatch k tid id out u := by
  refine ⟨r.installed.source tables files, ?_, fun b => r.backed (b.same tables files)⟩
  intro v returned
  obtain ⟨task, table, descriptions⟩ := r.refused v returned
  exact ⟨task, table.trans tables, descriptions.trans files⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem exec_table_release {k built u : KernelData} {actor old fresh es} {files table : FileTable}
    (source : k.fileTable? old.fileTable = some files)
    (installed : built.tasks = k.tasks.insert actor fresh)
    (tableAt : built.fileTables = k.fileTables.insert fresh.fileTable table)
    (above : fresh.fileTable.val = 1 + k.fileTables.foldl (fun n id _ => max n id.val) 0)
    (selected : table.descriptors = files.closeOnExec.descriptors)
    (opened : built.openFiles = k.openFiles) (free : VM.NoKvm built) (net : OnlyVsockSockets built)
    (ran : built.releaseDepartedE [old] = .ok (u, es)) : ExecTable k u actor old.fileTable := by
  have apart : old.fileTable ≠ fresh.fileTable := by
    have below := Execs.table_below_fold k old.fileTable files source
    intro same
    rw [← same] at above
    omega
  have retained := release_other_table free net apart ran
  have tasks := (release_spaces free net ran).tasks
  have found : built.fileTable? fresh.fileTable = some table := by
    simp only [KernelData.fileTable?, tableAt, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.ReflCmp.compare_self, ↓reduceIte]
  intro other was
  obtain rfl := Option.some.inj (source.symm.trans was)
  refine ⟨fresh, table, ?_, retained.table.trans found, selected, ?_⟩
  · simp only [KernelData.task?, tasks, installed, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.ReflCmp.compare_self, ↓reduceIte]
  · intro fd e slot file
    obtain ⟨_, _, _, present⟩ := retained.entries fd e ⟨table, found, slot, opened ▸ file⟩
    exact present

theorem exec_backed_release {k built u : KernelData} {old fresh files table es}
    (h : AllEntriesBacked k) (tab : k.fileTable? old.fileTable = some files)
    (tableAt : built.fileTables = k.fileTables.insert fresh table)
    (selected : table.descriptors = files.closeOnExec.descriptors) (opened : built.openFiles = k.openFiles)
    (free : VM.NoKvm built) (net : OnlyVsockSockets built) (ran : built.releaseDepartedE [old] = .ok (u, es)) :
    AllEntriesBacked u := by
  apply AllEntriesBacked.releaseDeparted _ free net ran
  apply h.copyTable tab tableAt opened
  intro fd e slot
  simp only [selected, FileTable.closeOnExec, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter'] at slot
  exact (Option.filter_eq_some_iff.mp slot).1

end ProvableZdr.Gate.Proof.KernelFrame
