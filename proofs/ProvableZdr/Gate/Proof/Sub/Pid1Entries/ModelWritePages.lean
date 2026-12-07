import ProvableZdr.Gate.Proof.Files.WeightsStorage
import LinuxUserProofs.VM.FileWritePages
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! One scalar checkpoint request spans at most 257 pages, including the two
partially covered end pages. This bounds the root charge even at an arbitrary
offset, provided the file has no live virtual mappings that would fill holes. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.Short
open Spec Spec.Gate LinuxUser LinuxUserProofs Files

private def InRange (pos i : Nat) : Prop :=
  i < BackingStore.pageCount weightsBytes ∨ pos / 4096 ≤ i ∧ i < pos / 4096 + 257

private def PageMap (first pos : Nat) (pages : Std.TreeMap Nat BackingStore.PageId) : Prop :=
  ∀ i page, pages[i]? = some page → InRange pos i ∧ first ≤ page

/-- The number of pages charged to the model file after one bounded request. -/
def PageCount (fs : FileSystem) : Prop :=
  ∀ c, fs.contents.get? 7 = some c → c.pages.length ≤ BackingStore.pageCount weightsBytes + 257

theorem old_count {k : KernelData} {first} (old : WeightsStorage first k) : PageCount k.fileSystem := by
  intro c found
  cases c with
  | unknown => exact Nat.zero_le _
  | known size pages => exact Nat.le_trans (old.contents _ _ found).2.count (Nat.le_add_right _ _)

private theorem map_count {first pos pages size} (m : PageMap first pos pages) :
    (FileContents.known size pages).pages.length ≤ BackingStore.pageCount weightsBytes + 257 := by
  have total := pages.nodup_keys.length_le_of_subset
    (l₂ := List.range (BackingStore.pageCount weightsBytes) ++ (List.range 257).map (pos / 4096 + ·))
    (fun {i} member => by
      obtain ⟨page,found⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp
        (Std.TreeMap.mem_keys.mp member))
      rcases (m i page found).1 with low | ⟨start, stop⟩
      · exact List.mem_append_left _ (List.mem_range.mpr low)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨i - pos/4096, List.mem_range.mpr (by omega), by omega⟩))
  simpa only [FileContents.pages,List.length_map,Std.TreeMap.length_toList,Std.TreeMap.length_keys,
    List.length_append,List.length_range] using total

private theorem PageMap.insert {first pos pages i page} (m : PageMap first pos pages)
    (index : InRange pos i) (fresh : first ≤ page) :
    PageMap first pos (pages.insert i page) := by
  intro j other found
  by_cases same : i = j
  · subst j
    rw [Std.TreeMap.getElem?_insert_self] at found
    cases found; exact ⟨index,fresh⟩
  · exact m j other (by simpa [Std.TreeMap.getElem?_insert,same] using found)

private theorem byte_frame {first pos} {state : WeightsBackingMap} {input : UInt8 × Nat}
    (m : PageMap first pos state.2) (fresh : first ≤ state.1.nextPage)
    (bound : input.2 < 1048576) :
    let next := weightsPutByte pos state input
    PageMap first pos next.2 ∧ first ≤ next.1.nextPage ∧ BootBacking first state.1 next.1 := by
  obtain ⟨store,pages⟩ := state
  let i := (pos + input.2) / BackingStore.pageSize
  let off := (pos + input.2) % BackingStore.pageSize
  have inside : off < BackingStore.pageSize := Nat.mod_lt _ (by decide)
  have ix : InRange pos i := by
    right
    change pos / 4096 ≤ (pos + input.2) / 4096 ∧ (pos + input.2) / 4096 < pos / 4096 + 257
    omega
  change first ≤ store.nextPage at fresh
  change PageMap first pos pages at m
  unfold weightsPutByte
  change _ ∧ _
  cases found : pages.get? i with
  | some page =>
    simp only [show pages.get? ((pos + input.2) / BackingStore.pageSize) = some page from found]
    exact ⟨m,fresh,(privconst% ProvableZdr.Gate.Proof.Files.WeightsBacking ProvableZdr.Gate.Proof.Files.write_high) _ (m _ _ found).2 inside _⟩
  | none =>
    simp only [show pages.get? ((pos + input.2) / BackingStore.pageSize) = none from found]
    exact ⟨m.insert ix fresh, Nat.le_succ_of_le fresh,
      (clear_fresh_boot store fresh).trans ((privconst% ProvableZdr.Gate.Proof.Files.WeightsBacking ProvableZdr.Gate.Proof.Files.write_high) _ fresh inside _)⟩

private theorem write_backing {first pos : Nat} {store : BackingStore} {pages : Std.TreeMap Nat BackingStore.PageId} (bytes : List UInt8)
    (m : PageMap first pos pages) (fresh : first ≤ store.nextPage)
    (bound : bytes.length ≤ 1048576) :
    let next := bytes.zipIdx.foldl (weightsPutByte pos) (store,pages)
    PageMap first pos next.2 ∧ first ≤ next.1.nextPage ∧ BootBacking first store next.1 := by
  have loop (xs : List (UInt8 × Nat)) (small : ∀ x ∈ xs, x.2 < 1048576)
      (st : WeightsBackingMap) (mapOk : PageMap first pos st.2) (cursor : first ≤ st.1.nextPage) :
      let next := xs.foldl (weightsPutByte pos) st
      PageMap first pos next.2 ∧ first ≤ next.1.nextPage ∧ BootBacking first st.1 next.1 := by
    induction xs generalizing st with
    | nil => exact ⟨mapOk,cursor,fun _ _ _ _ => rfl⟩
    | cons x xs ih =>
      obtain ⟨map',cursor',frame⟩ := byte_frame mapOk cursor (small x (by simp))
      obtain ⟨map'',cursor'',rest⟩ := ih (fun y mem => small y (.tail _ mem)) _ map' cursor'
      exact ⟨map'',cursor'',frame.trans rest⟩
  apply loop _ _ _ m fresh
  intro x member
  have offset := List.snd_lt_of_mem_zipIdx member
  omega


def KnownUnmapped (k : KernelData) : Prop :=
  ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) → VM.NoFileMappings k 7

theorem write_file {first k} (old : WeightsStorage first k) (unmapped : KnownUnmapped k)
    (pos : Nat) (data : List UInt8) (small : data.length ≤ 1048576) :
    PageCount (k.writeFile 7 pos data).fileSystem ∧ WeightsFileFrame first k (k.writeFile 7 pos data) := by
  have replace (store : BackingStore) (c : FileContents)
      (count : c.pages.length ≤ BackingStore.pageCount weightsBytes + 257) (bytes : BootBacking first k.backing store) :
      let u : KernelData := {k with backing := store, fileSystem := k.fileSystem.setContents 7 c}
      PageCount u.fileSystem ∧ WeightsFileFrame first k u := by
    refine ⟨?_,⟨rfl,rfl,fun _ => rfl,?_,bytes⟩⟩
    · intro d found
      change (k.fileSystem.contents.insert 7 c)[7]? = some d at found
      rw [Std.TreeMap.getElem?_insert_self] at found
      exact Option.some.inj found ▸ count
    · intro i ne
      change (k.fileSystem.contents.insert 7 c)[i]? = k.fileSystem.contents[i]?
      simp [Std.TreeMap.getElem?_insert,Ne.symm ne]
  unfold KernelData.writeFile
  split <;> try exact ⟨old_count old,.refl _⟩
  split
  · rename_i size pages found
    have oldMap := (old.contents size pages found).2
    obtain ⟨after,_,kept⟩ := write_backing (pos := pos) data
      (fun i page cell => ⟨.inl (oldMap i page cell).1,(oldMap i page cell).2⟩)
      old.cursor small
    generalize fold : List.foldl _ _ _ = st
    obtain ⟨store, ps⟩ := st
    change List.foldl (weightsPutByte pos) (k.backing,pages) data.zipIdx = (store,ps) at fold
    rw [fold] at after kept
    let u : KernelData := { k with backing := store, fileSystem := k.fileSystem.setContents 7 (.known (max size (pos + data.length)) ps) }
    change PageCount (u.syncFile 7).fileSystem ∧ WeightsFileFrame first k (u.syncFile 7)
    rw [VM.syncFile_of_unmapped u 7 (unmapped size pages found)]
    exact replace _ _ (map_count after) kept
  · exact replace _ _ (Nat.zero_le _) (fun _ _ _ _ => rfl)
  · exact ⟨old_count old,.refl _⟩

private abbrev charge := (privconst% ProvableZdr.Gate.Proof.Files.WeightsSpace ProvableZdr.Gate.Proof.Files.charge)

theorem root_capacity {fs : FileSystem} (fixed : BootFileContents fs)
    (count : PageCount fs) :
    charge fs ≤ rootCapacityBytes := by
  let boot := (bootRoot gateElf 0).tree
  have absent : boot.contents.get? 7 = none := rfl
  cases found : fs.contents.get? 7 with
  | none =>
    have same : fs.contents.toList = boot.contents.toList := by
      apply Std.TreeMap.Equiv.toList_eq
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro i
      by_cases atModel : i = 7
      · subst i; exact found.trans absent.symm
      · exact fixed i atModel
    change fs.contents.toList.foldl _ 0 ≤ rootCapacityBytes
    rw [same]
    exact Nat.le_trans (privconst% ProvableZdr.Gate.Proof.Files.WeightsSpace ProvableZdr.Gate.Proof.Files.boot_charge) (by decide)
  | some c =>
    have same : fs.contents.toList = (boot.contents.insert 7 c).toList := by
      apply Std.TreeMap.Equiv.toList_eq
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro i
      by_cases atModel : i = 7
      · subst i; simpa using found
      · simpa [Std.TreeMap.getElem?_insert, Ne.symm atModel] using fixed i atModel
    let bytes := fun (p : FileId × FileContents) => p.2.pages.length * BackingStore.pageSize
    have weigh (xs : List (FileId × FileContents)) :
        (xs.map bytes).sum = xs.foldl (fun n p => n + bytes p) 0 := by
      rw [List.sum_eq_foldl_nat,List.foldl_map]
    have noModel : boot.contents.toList.filter (fun p => decide (¬ (7 == p.1) = true)) = boot.contents.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨id,content⟩ mem
      have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      have ne : 7 ≠ id := by rintro rfl; rw [show boot.contents[7]? = none from absent] at lookup; contradiction
      simpa using ne
    change fs.contents.toList.foldl (fun n p => n + bytes p) 0 ≤ _
    rw [same,← weigh]
    have perm := (Std.TreeMap.toList_insert_perm (t := boot.contents) (k := 7) (v := c)).map bytes
    rw [perm.sum_nat,noModel,List.map_cons,List.sum_cons,weigh]
    have model := count c found
    change c.pages.length ≤ 1748390 at model
    change c.pages.length * 4096 + charge boot ≤ 7516192768
    have fixedBound : charge boot ≤ 909312 := (privconst% ProvableZdr.Gate.Proof.Files.WeightsSpace ProvableZdr.Gate.Proof.Files.boot_charge)
    omega

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.Short
