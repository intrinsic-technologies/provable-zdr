import ProvableZdr.Mallocng.Free.Model
import ProvableZdr.Mallocng.ReleaseRegion
import ProvableZdr.Llama2c.Basic.Space.Budget

/-! Live allocations and page accounting across a release, including recursive group release. -/

namespace ProvableZdr.Mallocng

open X86 LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (word Range AllInjective KeptBytes)

namespace Free

/-- Removing a meta removes only nested-group slots from the ordered slot list. -/
private theorem dropMeta_allocs (H : HeapState) (g : Meta) : (dropMeta H g).allocs = H.allocs := by
  unfold HeapState.allocs dropMeta
  rw [List.filterMap_filter]
  apply congrArg (fun f => H.slots.filterMap f)
  funext s
  cases s.occ <;> simp

private theorem unring_allocs (H : HeapState) (g : Meta) : (unring H g).allocs = H.allocs :=
  congrArg (List.filterMap _) (unring_parts H g).2.2.2.2

private theorem freeQueue_allocs (H : HeapState) (a : BitVec 64) : (freeQueue H a).allocs = H.allocs :=
  congrArg (List.filterMap _) (freeQueue_parts H a).2.2.2.2

/-- `nontrivial_free` may remove any number of nested groups. All remaining user allocations
stay in their original order. The caller has already invalidated the user slot. -/
theorem ntf_allocs {H H' g idx mi} (rel : NtfRel H g idx H' mi) : H'.allocs = H.allocs := by
  induction rel with
  | orOnly => rfl
  | requeue => rfl
  | releaseMapped => rw [freeQueue_allocs, dropMeta_allocs, unring_allocs]
  | releaseNested _ _ _ _ _ _ _ _ ih => rw [freeQueue_allocs, ih, dropMeta_allocs, unring_allocs]

private theorem unring_charges (H : HeapState) (g : Meta) :
    (unring H g).spent = H.spent ∧ (unring H g).dataBase = H.dataBase := by
  unfold unring
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem freeQueue_charges (H : HeapState) (a : BitVec 64) :
    (freeQueue H a).spent = H.spent ∧ (freeQueue H a).dataBase = H.dataBase := by
  unfold freeQueue; split <;> exact ⟨rfl, rfl⟩

theorem ntf_charges {H H' g idx mi} (rel : NtfRel H g idx H' mi) :
    H'.spent = H.spent ∧ H'.dataBase = H.dataBase := by
  induction rel with
  | orOnly | requeue => exact ⟨rfl, rfl⟩
  | @releaseMapped H g _ _ _ _ =>
    have q := freeQueue_charges (dropMeta (unring H g) g) g.addr
    have u := unring_charges H g
    exact ⟨q.1.trans u.1, q.2.trans u.2⟩
  | @releaseNested H g _ H' _ _ _ _ _ _ _ _ _ _ _ ih =>
    have q := freeQueue_charges H' g.addr
    have u := unring_charges H g
    exact ⟨q.1.trans (ih.1.trans u.1), q.2.trans (ih.2.trans u.2)⟩

/-- The successful `munmap` erases one region and charges its former pages to `spent`. -/
abbrev retireRegion := HeapState.unmapGroup

theorem retireRegion_pages (H : HeapState) {r : Region} (hr : r ∈ H.regions) :
    (retireRegion H r).dataPages = H.dataPages := HeapState.dataPages_unmapGroup hr

/-- The per-run increase in spent pages is exactly the number of released group pages. -/
theorem retireRegion_spent (H : HeapState) {r : Region} {owner : BitVec 64} {pages : Nat}
    (group : r.kind = .group owner) (len : r.len = pages * 4096) :
    (retireRegion H r).spent = H.spent + pages := by
  change H.spent + r.dataPages = _
  simp only [Region.dataPages, group, len]
  cases r.prov <;> omega

/-- The budget of the entry covers the actual address space after the kernel unmaps the pages. -/
theorem retireRegion_budget {H : HeapState} {r : Region} (hr : r ∈ H.regions)
    (sp : AddressSpace) (start pages : Nat)
    (before : ProvableZdr.Llama2c.Basic.Space.Budget.wp sp ≤ H.dataBase + H.dataPages) :
    ProvableZdr.Llama2c.Basic.Space.Budget.wp (sp.unmapPages start pages) ≤
      (retireRegion H r).dataBase + (retireRegion H r).dataPages := by
  rw [retireRegion_pages H hr]
  exact Nat.le_trans (ProvableZdr.Llama2c.Basic.Space.Budget.wp_unmapPages_le sp start pages) before

end Free

end ProvableZdr.Mallocng
