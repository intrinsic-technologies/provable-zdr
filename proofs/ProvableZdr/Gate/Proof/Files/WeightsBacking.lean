import ProvableZdr.Gate.Proof.Files.WeightsSpace
import LinuxUserProofs.Memory.Location
import LinuxUserProofs.VM.ImagePages

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUserProofs

/-- Logical indices belong to the checkpoint. Its physical pages are separate
from the original root image, which occupies the IDs below `first`. -/
def WeightsPageMap (first : Nat) (pages : Std.TreeMap Nat BackingStore.PageId) : Prop :=
  ∀ i page, pages[i]? = some page → i < BackingStore.pageCount weightsBytes ∧ first ≤ page

theorem WeightsPageMap.count {first pages size} (m : WeightsPageMap first pages) :
    (FileContents.known size pages).pages.length ≤ BackingStore.pageCount weightsBytes := by
  apply pages_le_of_indices
  intro i mem
  obtain ⟨page,found⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp
    (Std.TreeMap.mem_keys.mp mem))
  exact (m i page found).1

theorem WeightsPageMap.insert {first pages i page} (m : WeightsPageMap first pages)
    (index : i < BackingStore.pageCount weightsBytes) (fresh : first ≤ page) :
    WeightsPageMap first (pages.insert i page) := by
  intro j other found
  by_cases same : i = j
  · subst j
    rw [Std.TreeMap.getElem?_insert_self] at found
    cases found; exact ⟨index,fresh⟩
  · exact m j other (by simpa [Std.TreeMap.getElem?_insert,same] using found)

/-- Contents observed by the immutable boot files survive a backing update. -/
def BootBacking (first : Nat) (before after : BackingStore) : Prop :=
  ∀ page < first, ∀ off < BackingStore.pageSize, after.read page off = before.read page off

theorem BootBacking.trans {first a b c} (one : BootBacking first a b) (two : BootBacking first b c) :
    BootBacking first a c := fun p h o ho => (two p h o ho).trans (one p h o ho)

private theorem write_high (store : BackingStore) {first page off} (large : first ≤ page)
    (inside : off < BackingStore.pageSize) (value : UInt8) :
    BootBacking first store (store.write page off value) := by
  intro p low pos bound
  have diff : page ≠ p := by omega
  simp [Memory.read_write _ _ _ _ _ _ inside bound,diff]

/-- Allocating the next page, clearing it and updating it cannot touch a boot
page, even if the old backing map had stale bytes above its allocation cursor. -/
theorem clear_fresh_boot {first} (store : BackingStore) (fresh : first ≤ store.nextPage) :
    BootBacking first store ((store.allocate 1).2.clearPages store.nextPage 1) := by
  intro p low off bound
  exact VM.read_clearPages_outside (store.allocate 1).2 store.nextPage 1 p off bound
    (fun overlaps => (Nat.not_le_of_lt (Nat.lt_of_lt_of_le low fresh)) overlaps.1)

abbrev WeightsBackingMap := BackingStore × Std.TreeMap Nat BackingStore.PageId

/-- The byte update folded by the actual `KernelData.writeFile`. -/
def weightsPutByte (pos : Nat) (state : WeightsBackingMap) (input : UInt8 × Nat) : WeightsBackingMap :=
  let (store,pages) := state
  let atByte := pos + input.2
  let i := atByte / BackingStore.pageSize
  let off := atByte % BackingStore.pageSize
  match pages.get? i with
  | some page => (store.write page off input.1, pages)
  | none =>
    let (page,next) := store.allocate 1
    ((next.clearPages page 1).write page off input.1, pages.insert i page)

private theorem byte_frame {first pos} {state : WeightsBackingMap} {input : UInt8 × Nat}
    (m : WeightsPageMap first state.2) (fresh : first ≤ state.1.nextPage)
    (bound : pos + input.2 < weightsBytes) :
    let next := weightsPutByte pos state input
    WeightsPageMap first next.2 ∧ first ≤ next.1.nextPage ∧ BootBacking first state.1 next.1 := by
  obtain ⟨store,pages⟩ := state
  let i := (pos + input.2) / BackingStore.pageSize
  let off := (pos + input.2) % BackingStore.pageSize
  have inside : off < BackingStore.pageSize := Nat.mod_lt _ (by decide)
  have ix : i < BackingStore.pageCount weightsBytes := by
    change (pos + input.2) / 4096 < 1748133
    change pos + input.2 < 7160348928 at bound
    omega
  change first ≤ store.nextPage at fresh
  change WeightsPageMap first pages at m
  unfold weightsPutByte
  change _ ∧ _
  cases found : pages.get? i with
  | some page =>
    simp only [show pages.get? ((pos + input.2) / BackingStore.pageSize) = some page from found]
    exact ⟨m,fresh,write_high _ (m _ _ found).2 inside _⟩
  | none =>
    simp only [show pages.get? ((pos + input.2) / BackingStore.pageSize) = none from found]
    exact ⟨m.insert ix fresh, Nat.le_succ_of_le fresh,
      (clear_fresh_boot store fresh).trans (write_high _ fresh inside _)⟩

/-- The complete byte fold of a successful full or partial regular write
preserves every boot byte and bounds every allocated logical page. -/
theorem weights_write_backing {first pos : Nat} {store : BackingStore} {pages : Std.TreeMap Nat BackingStore.PageId} (bytes : List UInt8)
    (m : WeightsPageMap first pages) (fresh : first ≤ store.nextPage)
    (bound : pos + bytes.length ≤ weightsBytes) :
    let next := bytes.zipIdx.foldl (weightsPutByte pos) (store,pages)
    WeightsPageMap first next.2 ∧ first ≤ next.1.nextPage ∧ BootBacking first store next.1 := by
  have loop (xs : List (UInt8 × Nat)) (small : ∀ x ∈ xs, pos + x.2 < weightsBytes)
      (st : WeightsBackingMap) (mapOk : WeightsPageMap first st.2) (cursor : first ≤ st.1.nextPage) :
      let next := xs.foldl (weightsPutByte pos) st
      WeightsPageMap first next.2 ∧ first ≤ next.1.nextPage ∧ BootBacking first st.1 next.1 := by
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

end ProvableZdr.Gate.Proof.Files
