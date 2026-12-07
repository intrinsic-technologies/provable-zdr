import ProvableZdr.Spec.Llama2c.Basic
import LinuxUserProofs.VM.LoadArgs

namespace ProvableZdr.Llama2c.Deploy
open LinuxUser LinuxUser.Loader LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c

/-- Lookup in the consecutive page IDs allocated by the deployment record. -/
theorem insertPages {α : Type} (base count k : Nat) (value : Nat → α)
    (old : Std.TreeMap Nat α) :
    ((List.range count).foldl (fun m i => m.insert (base + i) (value i)) old)[k]? =
      if base ≤ k ∧ k < base + count then some (value (k - base)) else old[k]? := by
  induction count with
  | zero => simp [show ¬(base ≤ k ∧ k < base) by omega]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.TreeMap.getElem?_insert, ih]
    by_cases h : base + n = k
    · subst k
      simp
    · simp [h, show (k < base + (n + 1)) ↔ k < base + n by omega]

theorem pageMap_get (first count i : Nat) :
    (pageMap first count)[i]? = if i < count then some (first + i) else none := by
  have empty : ({} : Std.TreeMap Nat Nat)[i]? = none := rfl
  have h := insertPages 0 count i (first + ·) ({} : Std.TreeMap Nat Nat)
  rw [empty] at h
  simpa [pageMap] using h

private theorem pageMap_values (first count : Nat) :
    (pageMap first count).toList.map Prod.snd =
      (pageMap first count).keys.map (first + ·) := by
  rw [← Std.TreeMap.map_fst_toList_eq_keys, List.map_map]
  apply List.map_congr_left
  rintro ⟨i, v⟩ h
  have hv := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h
  rw [pageMap_get] at hv
  split at hv <;> simp_all

theorem pageMap_range {first count v : Nat}
    (h : v ∈ (pageMap first count).toList.map Prod.snd) : first ≤ v ∧ v < first + count := by
  obtain ⟨⟨i, v'⟩, hv, rfl⟩ := List.mem_map.mp h
  have hk := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hv
  rw [pageMap_get] at hk
  split at hk <;> simp_all <;> omega

theorem pageMap_unique (first count : Nat) :
    ((pageMap first count).toList.map Prod.snd).Nodup := by
  rw [pageMap_values]
  exact (Std.TreeMap.nodup_keys (t := pageMap first count)).map (first + ·) (fun a b h => by simpa using h)

/-- Counting distinct inherited pages by insertion agrees with the length of this page list. -/
theorem count_unique (xs : List Nat) (hx : xs.Nodup) :
    (xs.foldl (·.insert ·) (∅ : Std.TreeSet Nat)).size = xs.length := by
  suffices count : ∀ s : Std.TreeSet Nat, (∀ x ∈ xs, x ∉ s) →
      (xs.foldl (·.insert ·) s).size = s.size + xs.length by
    simpa using count ∅ (by simp)
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    intro s disjoint
    rw [List.foldl_cons, ih hx.2 _ (by
      intro y hy
      simp [(ne_of_mem_of_not_mem hy hx.1).symm, disjoint y (List.mem_cons_of_mem _ hy)]),
      Std.TreeSet.size_insert]
    have : ¬x ∈ s := disjoint _ List.mem_cons_self
    simp [this, Nat.add_assoc, Nat.add_comm]

theorem filePage_byte (byte : Nat → UInt8) (i : Nat) (o : Fin BackingStore.pageSize) :
    (filePage byte i).get o = byte (i * BackingStore.pageSize + o.val) := by
  simp [BackingStore.PageBytes.get, filePage, ByteArray.getElem_eq_getElem_data]

theorem backing_read (store : BackingStore) {p : Nat} {bytes : BackingStore.PageBytes}
    (h : store.pages[p]? = some bytes) (off : Nat) (ho : off < BackingStore.pageSize) :
    store.read p off = bytes.get ⟨off, ho⟩ := by
  simp [BackingStore.read, pageOf_of_lt p off ho, h, BackingStore.offsetOf, Nat.mod_eq_of_lt ho]

theorem built_read (prog : Executable) (input : Input) (launch : Launch) (choice : Choice)
    (tid : Tid) {p off : Nat} (hp : p < launch.inherited.backing.nextPage)
    (ho : off < BackingStore.pageSize) :
    (build P prog input launch choice tid none).external.backing.read p off =
      launch.inherited.backing.read p off := by
  rw [build_backing, image_stack_read _ _ _ _ _ _ ho]
  · unfold stackImage
    apply read_mapFresh_below <;> assumption
  · unfold stackImage
    rw [mapFresh_nextPage]
    exact Nat.lt_of_lt_of_le hp (Nat.le_add_right ..)

/-- A dense file with these per-page byte equations reads back its whole byte list. -/
theorem dense_read (bytes : List UInt8) (first : Nat) (store : BackingStore)
    (read : ∀ i, i < bytes.length → store.read (first + i / BackingStore.pageSize)
      (i % BackingStore.pageSize) = bytes.getD i 0) :
    FileContents.read (.known bytes.length (pageMap first (BackingStore.pageCount bytes.length)))
      store 0 bytes.length = some bytes := by
  simp only [FileContents.read, Nat.sub_zero, Nat.min_self, Nat.zero_add, Option.some.injEq]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < bytes.length := by simpa using hi
    have pg : i / BackingStore.pageSize < BackingStore.pageCount bytes.length := by
      unfold BackingStore.pageCount BackingStore.pageSize
      omega
    simp [FileContents.byte, Std.TreeMap.get?_eq_getElem?, pageMap_get, pg, read i h,
      List.getD_eq_getElem?_getD, h]

theorem page_inside {i size : Nat} (hi : i < size) :
    i / BackingStore.pageSize < BackingStore.pageCount size := by
  unfold BackingStore.pageCount BackingStore.pageSize
  omega

theorem chunkLength (bytes : Prelude.Bytes.Chunked) : bytes.toList.length = bytes.size := by
  simp [Prelude.Bytes.Chunked.toList, Prelude.Bytes.Chunked.toListFrom]

theorem chunkAt (bytes : Prelude.Bytes.Chunked) {i : Nat} (hi : i < bytes.size) :
    bytes.toList.getD i 0 = bytes.getD i := by
  simp [Prelude.Bytes.Chunked.toList, Prelude.Bytes.Chunked.toListFrom, List.getD_eq_getElem?_getD,
    hi]

end ProvableZdr.Llama2c.Deploy
