import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.OpenDescriptor

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- A descriptor-table erase releases fd 3 without changing the lower
descriptor slots or reservation bits.  This is the room reconstruction used
after the checkpoint fclose. -/
theorem availableAfterErase {a k : KernelData}
    (before : OpenLookup.Available a 3)
    (tables : k.currentFileTable? = a.currentFileTable?.map (fun t => t.erase 3)) :
    OpenLookup.Available k 3 := by
  intro table selected
  rw [tables] at selected
  cases old : a.currentFileTable? with
  | none => simp [old] at selected
  | some t =>
    have eq : t.erase 3 = table := by simpa [old] using selected
    rw [← eq]
    obtain ⟨free, prior⟩ := before t (by simp [old])
    refine ⟨?_, ?_⟩
    · change (t.descriptors.erase 3)[3]? = none
      simp
    · intro i hi
      have ne : i ≠ 3 := by omega
      have prev := prior i hi
      change (t.descriptors[i]?).isSome = true at prev
      change ((t.descriptors.erase 3)[i]?).isSome = true
      rw [Std.TreeMap.getElem?_erase]
      have ne' : ¬ 3 = i := by omega
      have cmp : compare 3 i ≠ Ordering.eq := fun h => ne' (Std.LawfulEqOrd.compare_eq_iff_eq.mp h)
      rw [ite_eq_right cmp]
      exact prev


/-- Opening fd 3 and closing it leaves the pre-open descriptor availability,
including all lower slots. -/
theorem availableAfterInstallErase {a k : KernelData} {entry : DescriptorEntry}
    (before : OpenLookup.Available a 3)
    (tables : k.currentFileTable? = a.currentFileTable?.map
      (fun t => (t.insert 3 entry).erase 3)) :
    OpenLookup.Available k 3 := by
  intro table selected
  rw [tables] at selected
  cases old : a.currentFileTable? with
  | none => simp [old] at selected
  | some t =>
    have eq : (t.insert 3 entry).erase 3 = table := by simpa [old] using selected
    rw [← eq]
    obtain ⟨free,prior⟩ := before t (by simp [old])
    refine ⟨?_,?_⟩
    · change ((t.descriptors.insert 3 entry).erase 3)[3]? = none
      simp
    · intro i hi
      have prev := prior i hi
      change (((t.descriptors.insert 3 entry).erase 3)[i]?).isSome = true
      rw [Std.TreeMap.getElem?_erase]
      have ne : i ≠ 3 := by omega
      have cmp : compare 3 i ≠ Ordering.eq :=
        fun h => ne ((Std.LawfulEqOrd.compare_eq_iff_eq.mp h).symm)
      simp only [Std.TreeMap.getElem?_insert, ite_eq_right cmp]
      exact prev

/-- The successful open installs the fresh fd-3 entry; the fclose table post
    then erases exactly that entry. -/
theorem tableAfterInstallErase {a d s : KernelData} {task : Task} {table : FileTable}
    {id : FileId}
    (taskFound : a.currentTask? = some task)
    (tableFound : a.currentFileTable? = some table)
    (installed : d = a.installOpenFile task.fileTable 3 (OpenLookup.releaseFile id) false)
    (erased : s.currentFileTable? = d.currentFileTable?.map (·.erase 3)) :
    s.currentFileTable? = a.currentFileTable?.map
      (fun t => (t.insert 3 ⟨a.freshOpenFile, false⟩).erase 3) := by
  rw [erased, installed, OpenLookup.installedTable taskFound tableFound 3 id, tableFound]
  rfl

/-- Rebuild the fd-3 lookup room from the universal kernel facts after the
    checkpoint close.  The descriptor table is the pre-open table with the
    temporary fd-3 insertion erased again. -/
theorem kernelRoomAfterInstallErase {l : Composition.Launch} {a : KernelData}
    {s : KernelState} {ptr : Ptr} {entry : DescriptorEntry} {table : FileTable}
    (kernel : Composition.Concrete.KernelFacts l s)
    (current : s.external.current = some l.tid)
    (path : ∀ space, s.external.currentSpace? = some space →
      OpenLookup.PathWord space s.external.backing ptr false)
    (before : OpenLookup.Available a 3)
    (selectedTable : s.external.currentFileTable? = some table)
    (tables : s.external.currentFileTable? =
      a.currentFileTable?.map (fun t => (t.insert 3 entry).erase 3)) :
    Nonempty (OpenEntry.KernelRoom s.external ptr false) := by
  obtain ⟨proc, lim, process, bound⟩ := kernel.nofileLimit
  obtain ⟨ctx, cwd⟩ := kernel.fsContext
  obtain ⟨space, selected, _⟩ := kernel.space
  obtain ⟨task, _, staged, _⟩ := kernel.staged
  have active : s.external.currentTask? = some task := by
    simp [KernelData.currentTask?, current, staged.found]
  have available : OpenLookup.Available s.external 3 := by
    apply availableAfterInstallErase before
    exact tables
  refine ⟨⟨task, proc, lim, space, table, ctx, active, process, bound,
    selected, selectedTable, cwd, kernel.idsMapped, kernel.noKvm, path space selected,
    available⟩⟩

end ProvableZdr.Llama2c.ReadCheckpoint
