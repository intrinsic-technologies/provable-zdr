import ProvableZdr.Gate.Proof.Files.WeightsBacking
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.FileWritePages

/-! # Appending to a dense regular file

`KernelData.writeFile` at the end of a file whose page map has no hole below
its size. The new page map has no hole below the new size either, so the
synchronization of the file's mappings allocates nothing, and the file reads
back as the old bytes followed by the written ones. Nothing here assumes that
the file is unmapped. -/

namespace ProvableZdr.Gate.Proof.Files.ModelWrite
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Each stored byte keeps every page and leaves one at its own index. -/
private theorem put_present (pos : Nat) (state : WeightsBackingMap) (input : UInt8 × Nat) :
    (∀ i, (state.2.get? i).isSome = true → ((weightsPutByte pos state input).2.get? i).isSome = true) ∧
      ((weightsPutByte pos state input).2.get? ((pos + input.2) / BackingStore.pageSize)).isSome = true := by
  obtain ⟨store,pages⟩ := state
  cases found : pages.get? ((pos + input.2) / BackingStore.pageSize) with
  | some page =>
    have same : (weightsPutByte pos (store,pages) input).2 = pages := by
      unfold weightsPutByte
      simp only [found]
    rw [same]
    exact ⟨fun _ kept => kept,by rw [found]; rfl⟩
  | none =>
    have added : (weightsPutByte pos (store,pages) input).2 =
        pages.insert ((pos + input.2) / BackingStore.pageSize) store.nextPage := by
      unfold weightsPutByte
      simp only [found]
      rfl
    rw [added]
    refine ⟨fun i kept => ?_,?_⟩
    · rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
      split
      · rfl
      · exact kept
    · rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
      rfl

private theorem fold_present (pos : Nat) (xs : List (UInt8 × Nat)) (state : WeightsBackingMap) :
    (∀ i, (state.2.get? i).isSome = true →
        ((xs.foldl (weightsPutByte pos) state).2.get? i).isSome = true) ∧
      ∀ x ∈ xs, ((xs.foldl (weightsPutByte pos) state).2.get?
        ((pos + x.2) / BackingStore.pageSize)).isSome = true := by
  induction xs generalizing state with
  | nil => exact ⟨fun _ kept => kept,fun _ member => nomatch member⟩
  | cons x xs ih =>
    obtain ⟨keeps,here⟩ := put_present pos state x
    obtain ⟨later,each⟩ := ih (weightsPutByte pos state x)
    refine ⟨fun i kept => later i (keeps i kept),fun y member => ?_⟩
    rcases List.mem_cons.mp member with rfl | tail
    · exact later _ here
    · exact each y tail

/-- A nonempty write to known contents, before its mappings are synchronized:
the byte and allocation frame of `VM.writeFile_pages`, and a page at every
written position. -/
theorem writeFile_presync {k : KernelData} {file : FileId} {size : Nat} {pages : VM.FilePageMap}
    (found : k.fileSystem.contents.get? file = some (.known size pages))
    (layout : VM.FilePageLayout k.backing pages) (pos : Nat) {bytes : List UInt8} (nonempty : bytes ≠ []) :
    ∃ b' pages', k.writeFile file pos bytes =
        ({ k with backing := b', fileSystem :=
            k.fileSystem.setContents file (.known (max size (pos + bytes.length)) pages') } :
          KernelData).syncFile file ∧
      VM.FilePagesExtended k.backing pages b' pages' ∧
      (∀ q, FileContents.byte pages' b' q =
        VM.fileWriteByteAt (FileContents.byte pages k.backing) pos bytes q) ∧
      (∀ i, (pages.get? i).isSome = true → (pages'.get? i).isSome = true) ∧
      ∀ j, j < bytes.length → (pages'.get? ((pos + j) / BackingStore.pageSize)).isSome = true := by
  have spec := (privconst% LinuxUserProofs.VM.FileWritePages LinuxUserProofs.VM.storeFileBytes_spec)
    pos bytes 0 k.backing pages layout
  have present := fold_present pos bytes.zipIdx (k.backing,pages)
  unfold KernelData.writeFile
  simp only [List.isEmpty_iff, nonempty, ↓reduceIte, found]
  generalize result : List.foldl _ _ bytes.zipIdx = state
  obtain ⟨b',pages'⟩ := state
  have mine : bytes.zipIdx.foldl (weightsPutByte pos) (k.backing,pages) = (b',pages') := result
  change bytes.zipIdx.foldl (fun state bv =>
    (privconst% LinuxUserProofs.VM.FileWritePages LinuxUserProofs.VM.storeFileByte)
      state.1 state.2 (pos + bv.2) bv.1) (k.backing, pages) = (b', pages') at result
  rw [result] at spec
  rw [mine] at present
  obtain ⟨extended,byte⟩ : VM.FilePagesExtended k.backing pages b' pages' ∧
      ∀ q, FileContents.byte pages' b' q =
        VM.fileWriteByteAt (FileContents.byte pages k.backing) pos bytes q := by
    simpa only [Nat.add_zero] using spec
  refine ⟨b',pages',rfl,extended,byte,present.1,fun j inside => ?_⟩
  exact present.2 (bytes[j],j) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside))

/-- No hole below the size: there is nothing for a mapping to fill. -/
theorem fillHoles_dense {k : KernelData} {file : FileId} {size : Nat} {pages : VM.FilePageMap}
    (found : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i, i < BackingStore.pageCount size → (pages.get? i).isSome = true) (indices : List Nat) :
    k.fillHoles file indices = k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => u = k) _ _ rfl
  intro acc same index _
  subst same
  split
  · rename_i size' pages' found'
    cases Option.some.inj (found.symm.trans found')
    split
    · rfl
    · rename_i hole
      refine (hole ?_).elim
      by_cases outside : BackingStore.pageCount size ≤ index
      · rw [decide_eq_true outside, Bool.true_or]
      · rw [dense index (Nat.lt_of_not_ge outside), Bool.or_true]
  · rfl

/-- Synchronizing the mappings of a file without holes changes address spaces only. -/
theorem syncFile_dense {k : KernelData} {file : FileId} {size : Nat} {pages : VM.FilePageMap}
    (found : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i, i < BackingStore.pageCount size → (pages.get? i).isSome = true) :
    (k.syncFile file).fileSystem = k.fileSystem ∧ (k.syncFile file).backing = k.backing := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · rw [fillHoles_dense found dense]
    split <;> exact ⟨rfl,rfl⟩

/-- Reading the whole of known contents lists the byte at each position. -/
theorem read_all (size : Nat) (pages : VM.FilePageMap) (b : BackingStore) :
    FileContents.read (.known size pages) b 0 size =
      some ((List.range size).map (FileContents.byte pages b)) := by
  simp [FileContents.read]

theorem read_all_iff {size : Nat} {pages : VM.FilePageMap} {b : BackingStore} {l : List UInt8}
    (len : l.length = size) :
    FileContents.read (.known size pages) b 0 size = some l ↔
      ∀ q, q < size → l[q]? = some (FileContents.byte pages b q) := by
  subst len
  rw [read_all]
  constructor
  · intro eq q inside
    rw [← Option.some.inj eq, List.getElem?_map, List.getElem?_range inside]
    rfl
  · intro each
    congr 1
    apply List.ext_getElem?
    intro q
    by_cases inside : q < l.length
    · rw [each q inside, List.getElem?_map, List.getElem?_range inside]
      rfl
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt inside),
        List.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- A file byte depends on the store only through the bytes of the file's pages. -/
theorem byte_congr {pages : VM.FilePageMap} {b b' : BackingStore}
    (same : ∀ i p, pages.get? i = some p → ∀ off, off < BackingStore.pageSize →
      b'.read p off = b.read p off) (q : Nat) :
    FileContents.byte pages b' q = FileContents.byte pages b q := by
  unfold FileContents.byte
  split
  · rfl
  · rename_i page found
    exact same _ page found _ (Nat.mod_lt _ (by decide))

theorem read_congr {size : Nat} {pages : VM.FilePageMap} {b b' : BackingStore}
    (same : ∀ i p, pages.get? i = some p → ∀ off, off < BackingStore.pageSize →
      b'.read p off = b.read p off) :
    FileContents.read (.known size pages) b' 0 size = FileContents.read (.known size pages) b 0 size := by
  rw [read_all, read_all]
  exact congrArg some (List.map_congr_left (fun q _ => byte_congr same q))

/-- An append to a dense file of known bytes: the file stays dense and reads
back as the old bytes followed by the new ones. -/
theorem append_file {k : KernelData} {old data : List UInt8} {pages : VM.FilePageMap}
    (found : k.fileSystem.contents.get? 7 = some (.known old.length pages))
    (layout : VM.FilePageLayout k.backing pages)
    (dense : ∀ i, i < BackingStore.pageCount old.length → (pages.get? i).isSome = true)
    (bytes : FileContents.read (.known old.length pages) k.backing 0 old.length = some old)
    (nonempty : data ≠ []) :
    ∃ pages', (k.writeFile 7 old.length data).fileSystem.contents.get? 7 =
        some (.known (old ++ data).length pages') ∧
      (∀ i, i < BackingStore.pageCount (old ++ data).length → (pages'.get? i).isSome = true) ∧
      FileContents.read (.known (old ++ data).length pages') (k.writeFile 7 old.length data).backing 0
        (old ++ data).length = some (old ++ data) := by
  obtain ⟨b',pages',wrote,_,byte,keeps,stored⟩ := writeFile_presync found layout old.length nonempty
  have total : max old.length (old.length + data.length) = (old ++ data).length := by
    rw [List.length_append]; omega
  rw [total] at wrote
  have ps : BackingStore.pageSize = 4096 := rfl
  have full : ∀ i, i < BackingStore.pageCount (old ++ data).length → (pages'.get? i).isSome = true := by
    intro i inside
    by_cases low : i < BackingStore.pageCount old.length
    · exact keeps i (dense i low)
    · have here := stored (i * BackingStore.pageSize - old.length) (by
        simp only [BackingStore.pageCount, ps, List.length_append] at inside low ⊢; omega)
      have index : (old.length + (i * BackingStore.pageSize - old.length)) / BackingStore.pageSize = i := by
        simp only [BackingStore.pageCount, ps] at low ⊢; omega
      rwa [index] at here
  have row : (({ k with backing := b', fileSystem :=
      k.fileSystem.setContents 7 (.known (old ++ data).length pages') } :
        KernelData)).fileSystem.contents.get? 7 = some (.known (old ++ data).length pages') := by
    change (k.fileSystem.contents.insert 7 _)[7]? = _
    rw [Std.TreeMap.getElem?_insert_self]
  obtain ⟨tree,back⟩ := syncFile_dense row full
  refine ⟨pages',?_,full,?_⟩
  · rw [wrote, tree]
    exact row
  · rw [wrote, back]
    change FileContents.read (.known (old ++ data).length pages') b' 0 (old ++ data).length = _
    refine (read_all_iff rfl).mpr ?_
    intro q inside
    have prior := (read_all_iff rfl).mp bytes
    rw [byte q]
    unfold VM.fileWriteByteAt
    by_cases before : q < old.length
    · simp only [before, ↓reduceIte]
      rw [List.getElem?_append_left before]
      exact prior q before
    · have rest : q - old.length < data.length := by
        rw [List.length_append] at inside; omega
      simp only [before, ↓reduceIte]
      rw [List.getElem?_append_right (Nat.le_of_not_lt before), List.getElem?_eq_getElem rest]
      rfl

end ProvableZdr.Gate.Proof.Files.ModelWrite
