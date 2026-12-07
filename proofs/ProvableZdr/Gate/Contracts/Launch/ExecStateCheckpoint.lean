import ProvableZdr.Gate.Contracts.Launch.ExecTree

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

/-- A passive edge preserves the page map and every mapped byte of inode 7.
This works for an arbitrarily allocated checkpoint, including a partial last page. -/
theorem checkpoint_data_after {e : Edge} {bytes} (quiet : UnchangedModel e)
    (before : FileData e.before 7 bytes) : FileData e.after 7 bytes := by
  obtain ⟨pages,found,dense,readback⟩ := before
  obtain ⟨contents,backing⟩ := quiet
  refine ⟨pages,contents.symm.trans found,dense,?_⟩
  suffices point : ∀ i, FileContents.byte pages e.after.external.backing i =
      FileContents.byte pages e.before.external.backing i by
    simpa only [FileContents.read,point] using readback
  intro i
  unfold FileContents.byte
  cases page : pages.get? (i / BackingStore.pageSize) with
  | none => rfl
  | some p =>
    have member : p ∈ (FileContents.known bytes.length pages).pages :=
      List.mem_map.mpr ⟨(_,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr page,rfl⟩
    exact (backing _ found p member _ (Nat.mod_lt _ (by decide))).symm

end ProvableZdr.Gate.Proof.Files
