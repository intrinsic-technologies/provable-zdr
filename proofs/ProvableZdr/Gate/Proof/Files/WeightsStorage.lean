import ProvableZdr.Gate.Proof.Files.WeightsBacking

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

/-- Storage facts that hold both before and after a checkpoint write. -/
structure WeightsStorage (first : Nat) (k : KernelData) : Prop where
  cursor : first ≤ k.backing.nextPage
  contents : ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) →
    size ≤ weightsBytes ∧ WeightsPageMap first pages

/-- A regular write can change the target file's contents, its mappings and
its backing. These are the parts of the original root it must preserve. -/
structure WeightsFileFrame (first : Nat) (k u : KernelData) : Prop where
  dirs : u.fileSystem.directories = k.fileSystem.directories
  next : u.fileSystem.nextFile = k.fileSystem.nextFile
  metadata : ∀ i, u.fileSystem.metadata.get? i = k.fileSystem.metadata.get? i
  others : ∀ i, i ≠ 7 → u.fileSystem.contents.get? i = k.fileSystem.contents.get? i
  bytes : BootBacking first k.backing u.backing

theorem WeightsFileFrame.refl {first} (k : KernelData) : WeightsFileFrame first k k :=
  ⟨rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem WeightsFileFrame.trans {first k u v} (a : WeightsFileFrame first k u)
    (b : WeightsFileFrame first u v) : WeightsFileFrame first k v :=
  ⟨b.dirs.trans a.dirs,b.next.trans a.next,fun i => (b.metadata i).trans (a.metadata i),
    fun i ne => (b.others i ne).trans (a.others i ne),a.bytes.trans b.bytes⟩

private theorem replace {first} (k : KernelData) {store : BackingStore} (c : FileContents)
    (fresh : first ≤ store.nextPage) (ok : ∀ n ps, c = .known n ps → n ≤ weightsBytes ∧ WeightsPageMap first ps)
    (frame : BootBacking first k.backing store) :
    let next := {k with backing := store, fileSystem := k.fileSystem.setContents 7 c}
    WeightsStorage first next ∧ WeightsFileFrame first k next := by
  refine ⟨⟨fresh,?_⟩,⟨rfl,rfl,fun _ => rfl,?_,frame⟩⟩
  · intro size ps found
    change (k.fileSystem.contents.insert 7 c)[7]? = some (.known size ps) at found
    rw [Std.TreeMap.getElem?_insert_self] at found
    exact ok _ _ (Option.some.inj found)
  · intro i ne
    change (k.fileSystem.contents.insert 7 c)[i]? = k.fileSystem.contents[i]?
    simp [Std.TreeMap.getElem?_insert,Ne.symm ne]

private theorem fill {first k} (old : WeightsStorage first k) (indices : List Nat) :
    WeightsStorage first (k.fillHoles 7 indices) ∧ WeightsFileFrame first k (k.fillHoles 7 indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => WeightsStorage first u ∧ WeightsFileFrame first k u)
    _ _ ⟨old,.refl _⟩
  intro acc ih index _
  split <;> try exact ih
  rename_i size pages found
  split <;> try exact ih
  rename_i hole
  obtain ⟨length,map⟩ := ih.1.contents size pages found
  have indexBound : index < BackingStore.pageCount size := by
    exact Nat.lt_of_not_ge (fun outside => hole (by simp [outside]))
  have fits : BackingStore.pageCount size ≤ BackingStore.pageCount weightsBytes := by
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right length _) _)
  obtain ⟨storage,frame⟩ := replace acc (.known size (pages.insert index acc.backing.nextPage))
    (Nat.le_succ_of_le ih.1.cursor) (fun _ _ eq => by
      cases eq; exact ⟨length,map.insert (Nat.lt_of_lt_of_le indexBound fits) ih.1.cursor⟩)
    (clear_fresh_boot _ ih.1.cursor)
  exact ⟨storage,ih.2.trans frame⟩

private theorem sync {first k} (old : WeightsStorage first k) :
    WeightsStorage first (k.syncFile 7) ∧ WeightsFileFrame first k (k.syncFile 7) := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try exact ⟨old,.refl _⟩
  generalize mappedEq : (k.spaces.foldl _ _) = indices
  have filled := fill old indices
  split <;> exact ⟨⟨filled.1.cursor,filled.1.contents⟩,
    ⟨filled.2.dirs,filled.2.next,filled.2.metadata,filled.2.others,filled.2.bytes⟩⟩

/-- The model's actual byte fold followed by synchronization of every file
mapping. The checkpoint's known size and its sparse page indices stay bounded. -/
theorem weights_write_file {first k} (old : WeightsStorage first k) (pos : Nat) (data : List UInt8)
    (bound : pos + data.length ≤ weightsBytes) :
    WeightsStorage first (k.writeFile 7 pos data) ∧ WeightsFileFrame first k (k.writeFile 7 pos data) := by
  unfold KernelData.writeFile
  split <;> try exact ⟨old,.refl _⟩
  split
  · rename_i size ps found
    obtain ⟨len,map⟩ := old.contents _ _ found
    obtain ⟨newMap,cursor,bytes⟩ := weights_write_backing data map old.cursor bound
    obtain ⟨storage,frame⟩ := replace k (.known (max size (pos+data.length)) _)
      cursor (fun _ _ eq => by cases eq; exact ⟨Nat.max_le_of_le_of_le len bound,newMap⟩) bytes
    obtain ⟨endStorage,synced⟩ := sync storage
    exact ⟨endStorage,frame.trans synced⟩
  · exact replace k (.unknown _) old.cursor (fun _ _ h => by cases h) (fun _ _ _ _ => rfl)
  · exact ⟨old,.refl _⟩

end ProvableZdr.Gate.Proof.Files
