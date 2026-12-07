import ProvableZdr.Gate.Proof.Files.OpenExecution

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser

private theorem insert_bounded {α} (m : Std.TreeMap Nat α compare) {n file} (v : α)
    (keys : ∀ i ∈ m.keys, i < n) (small : file < n) :
    ∀ i ∈ (m.insert file v).keys, i < n := by
  intro i member
  by_cases h : i = file
  · simpa only [h] using small
  · apply keys i
    simpa [Std.TreeMap.mem_keys,Ne.symm h] using member

private theorem replaceContents {k n} (old : BoundedReferences n k) {file} (small : file < n)
    (v : FileContents) (backing : BackingStore) :
    BoundedReferences n {k with backing, fileSystem := k.fileSystem.setContents file v} :=
  ⟨⟨insert_bounded _ v old.tree.contents small,old.tree.metaKeys,old.tree.dirs⟩,
    old.cwd,old.opened,old.spaces,old.execs⟩

private theorem fill {k n file} (old : BoundedReferences n k) (small : file < n) (indices : List Nat) :
    BoundedReferences n (k.fillHoles file indices) ∧
    (k.fillHoles file indices).fileSystem.nextFile = k.fileSystem.nextFile := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => BoundedReferences n u ∧ u.fileSystem.nextFile = k.fileSystem.nextFile) _ _ (And.intro old rfl)
  intro acc ih i _
  split <;> try exact ih
  split <;> try exact ih
  exact ⟨replaceContents ih.1 small _ _,ih.2⟩

/-- Updating page mappings after a file changes preserves every region's file ID
and the executable in each address space. -/
theorem sync_file_references {k n file} (old : BoundedReferences n k) (small : file < n) :
    BoundedReferences n (k.syncFile file) ∧ (k.syncFile file).fileSystem.nextFile = k.fileSystem.nextFile := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try exact ⟨old,rfl⟩
  generalize mappedEq : (k.spaces.foldl _ _) = indices
  have full := fill old small indices
  split <;> try exact full
  refine ⟨⟨full.1.tree,full.1.cwd,full.1.opened,?_,full.1.execs⟩,full.2⟩
  rintro ⟨id,sp⟩ mem
  have got := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (((k.fillHoles file indices).spaces.map _)[id]?) = some sp at got
  rw [Std.TreeMap.getElem?_map] at got
  obtain ⟨prev,was,rfl⟩ := Option.map_eq_some_iff.mp got
  exact full.1.spaces (id,prev) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)

theorem truncate_contents_references {k n file} (old : BoundedReferences n k) (small : file < n)
    (size : Nat) : BoundedReferences n (k.truncateFileContents file size) ∧
      (k.truncateFileContents file size).fileSystem.nextFile = k.fileSystem.nextFile := by
  unfold KernelData.truncateFileContents
  split <;> try exact ⟨old,rfl⟩
  apply sync_file_references (replaceContents old small _ _) small

theorem truncate_references {k n file} (old : BoundedReferences n k) (small : file < n)
    (size : Nat) (creds : Credentials) : BoundedReferences n (k.truncateFile file size creds) ∧
      (k.truncateFile file size creds).fileSystem.nextFile = k.fileSystem.nextFile := by
  unfold KernelData.truncateFile
  split <;> try exact ⟨old,rfl⟩
  obtain ⟨prior,same⟩ := truncate_contents_references old small size
  refine ⟨⟨⟨prior.tree.contents,?_,prior.tree.dirs⟩,prior.cwd,prior.opened,
    prior.spaces,prior.execs⟩,same⟩
  intro i mem
  by_cases eq : i = file
  · exact eq ▸ small
  · apply prior.tree.metaKeys
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?] at mem ⊢
    rw [Std.TreeMap.getElem?_modify] at mem
    split at mem
    · exact (eq (Std.LawfulEqCmp.eq_of_compare ‹_›).symm).elim
    · exact mem

end ProvableZdr.Gate.Proof.Files
