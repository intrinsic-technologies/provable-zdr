import ProvableZdr.Gate.Proof.Machine.ProcessHandlers

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Only tasks still holding resources need entries in the three resource tables. -/
theorem HandlerState.resourceTables {k : KernelData} {child} (h : HandlerState child k)
    (spaces : Std.TreeMap AddressSpaceId AddressSpace) (tables : Std.TreeMap FileTableId FileTable)
    (contexts : Std.TreeMap FsContextId FsContext)
    (keys : ∀ tid t, k.task? tid = some t → t.holdsResources = true →
      (k.spaces.contains t.space && k.fileTables.contains t.fileTable && k.fsContexts.contains t.fsContext) = true →
      (spaces.contains t.space && tables.contains t.fileTable && contexts.contains t.fsContext) = true) :
    HandlerState child {k with spaces, fileTables := tables, fsContexts := contexts} := by
  have f := h.facts
  refine ⟨⟨f.domain.of_domains (fun _ m => m) (fun _ m => m), ?_, f.groups, f.fork.of_tables rfl rfl rfl,
    f.parents.of_processes rfl, f.leaders.of_tables rfl, f.noNotification, f.initParent.of_processes rfl,
    f.waits.of_tasks rfl⟩, ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩
  have src := Bool.and_eq_true_iff.mp f.tasks
  apply Bool.and_eq_true_iff.mpr ⟨src.1, List.all_eq_true.mpr ?_⟩
  rintro ⟨tid, t⟩ mem
  have old := List.all_eq_true.mp src.2 (tid, t) mem
  simp only [Bool.and_eq_true] at old ⊢
  obtain ⟨⟨⟨⟨⟨row, res⟩, exec⟩, rseq⟩, notify⟩, wait⟩ := old
  refine ⟨⟨⟨⟨⟨row, ?_⟩, exec⟩, rseq⟩, notify⟩, wait⟩
  cases held : t.holdsResources with
  | false => rfl
  | true =>
    simp only [held, Bool.not_true, Bool.false_or] at res ⊢
    exact keys tid t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem) held res

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem HandlerState.modifyFileTable {k : KernelData} {child} (h : HandlerState child k) (id : FileTableId)
    (edit : FileTable → FileTable) : HandlerState child (k.modifyFileTable id edit) := by
  apply h.resourceTables
  intro _ _ _ _ before
  simpa only [Std.TreeMap.contains_modify] using before

end ProvableZdr.Gate.Proof.Procs
