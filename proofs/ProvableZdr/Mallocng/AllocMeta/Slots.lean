import ProvableZdr.Mallocng.Layout

/-!
# Area slots: where `alloc_meta` hands out a meta

`alloc_meta` returns a meta struct that is no struct of the heap yet: slot `k` of a meta area
(`AreaSlot`), issued by this call. These are the layout lemmas of `Layout.lean` (stated there for
the structs in use or free) for any area slot: inside its area's region, apart from every other
area slot, from the context, the group zone, the static fields and every area's `check` word; and
for a slot that is not in use or free, apart from every field of the heap (`fields_apart_slot`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

/-- Slot `k` of a meta area of `H`. -/
def AreaSlot (H : HeapState) (a : BitVec 64) : Prop :=
  ∃ A ∈ H.areas, ∃ k < areaSlots, a = metaSlot A k

variable {E : HeapEnv} {H : HeapState}

namespace HeapLayout

theorem areaSlot_of_issued (hwf : HeapLayout E H) {a : BitVec 64}
    (ha : a ∈ H.metaAddrs ++ H.freeAddrs) : AreaSlot H a := by
  obtain ⟨A, hA, k, hk, rfl, -⟩ := hwf.issued a ha
  exact ⟨A, hA, k, hk, rfl⟩

theorem slot_within (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a) :
    ∃ A ∈ H.areas, ∃ k < areaSlots, a = metaSlot A k ∧ A.toNat % 4096 = 0 ∧
      A.toNat + 4096 ≤ Memory.userLimit ∧ a.toNat = A.toNat + (areaHeader + metaBytes * k) ∧
      ∃ prov, (⟨A, 4096, prov, .metaArea⟩ : Region) ∈ H.regions := by
  obtain ⟨A, hA, k, hk, rfl⟩ := ha
  obtain ⟨prov, hreg⟩ := hwf.areaRegion A hA
  have hal := hwf.areaAligned A hA
  have hlow := hwf.regionsLow _ hreg
  exact ⟨A, hA, k, hk, rfl, hal, hlow, metaSlot_toNat hal hk, prov, hreg⟩

theorem slot_region (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a) :
    ∃ r ∈ H.regions, r.kind = .metaArea ∧ Within (a, metaBytes) r.range ∧
      r.base.toNat + r.len ≤ Memory.userLimit := by
  obtain ⟨A, -, k, hk, -, -, hlow, hv, prov, hreg⟩ := hwf.slot_within ha
  refine ⟨_, hreg, rfl, ?_, hlow⟩
  have := metaSlot_lt hk
  simp only [Within, Region.range]
  simp only [areaHeader, metaBytes, areaSlots] at hv hk this ⊢
  omega

theorem slot_low (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a) :
    a.toNat + metaBytes ≤ Memory.userLimit := by
  obtain ⟨r, -, -, hw, hl⟩ := hwf.slot_region ha
  unfold Within at hw; simp only [Region.range] at hw; omega

theorem slots_disjoint (hwf : HeapLayout E H) {a b : BitVec 64} (ha : AreaSlot H a)
    (hb : AreaSlot H b) (hne : a ≠ b) : NumDisjoint (a, metaBytes) (b, metaBytes) := by
  obtain ⟨A, hA, k, hk, rfl, hAal, -, hav, pa, hra⟩ := hwf.slot_within ha
  obtain ⟨B, hB, j, hj, rfl, hBal, -, hbv, pb, hrb⟩ := hwf.slot_within hb
  have hka := metaSlot_lt hk
  have hjb := metaSlot_lt hj
  by_cases hAB : A = B
  · subst hAB
    have hkj : k ≠ j := by rintro rfl; exact hne rfl
    unfold NumDisjoint; simp only [hav, hbv]
    simp only [areaHeader, metaBytes, areaSlots] at *
    rcases Nat.lt_or_gt_of_ne hkj with h | h
    · left; have : 40 * k + 40 ≤ 40 * j := by omega
      omega
    · right; have : 40 * j + 40 ≤ 40 * k := by omega
      omega
  · have hrr : (⟨A, 4096, pa, .metaArea⟩ : Region) ≠ ⟨B, 4096, pb, .metaArea⟩ := by
      intro h; injection h with h1; exact hAB h1
    have hd := hwf.regions_disjoint hra hrb hrr
    apply NumDisjoint.within _ _ hd
    · simp only [Within, Region.range, hav]
      simp only [areaHeader, metaBytes, areaSlots] at *; omega
    · simp only [Within, Region.range, hbv]
      simp only [areaHeader, metaBytes, areaSlots] at *; omega

theorem slot_ctx (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a) :
    NumDisjoint (a, metaBytes) (ctxAddr, ctxSize) := by
  obtain ⟨r, hr, -, hw, -⟩ := hwf.slot_region ha
  exact NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regionsCtx r hr)

theorem slot_groupZone (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a) {f : Field}
    (hf : f ∈ H.groupZoneFields) : NumDisjoint f.range (a, metaBytes) := by
  obtain ⟨r, hr, hk, hw, -⟩ := hwf.slot_region ha
  obtain ⟨s, hs, ⟨o, hko⟩, h1, h2⟩ := hwf.groupZone f hf
  have hne : s ≠ r := by intro h; subst h; rw [hk] at hko; cases hko
  exact NumDisjoint.within (show Within f.range s.range from ⟨h1, h2⟩) hw
    (hwf.regions_disjoint hs hr hne)

theorem slot_static (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a) {f : Field}
    (hf : f ∈ rodataFields ++ globalFields) : NumDisjoint f.range (a, metaBytes) := by
  obtain ⟨r, hr, -, hw, -⟩ := hwf.slot_region ha
  exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (hwf.staticApart r hr f hf).symm

theorem slot_area (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a) {A' : BitVec 64}
    (hA' : A' ∈ H.areas) : NumDisjoint (A', 8) (a, metaBytes) := by
  obtain ⟨A, hA, k, hk, rfl, hAal, -, hav, pa, hra⟩ := hwf.slot_within ha
  obtain ⟨pb, hrb⟩ := hwf.areaRegion A' hA'
  by_cases hAA : A = A'
  · subst hAA; unfold NumDisjoint; simp only [hav]
    simp only [areaHeader, metaBytes, areaSlots] at *; omega
  · have hrr : (⟨A', 4096, pb, .metaArea⟩ : Region) ≠ ⟨A, 4096, pa, .metaArea⟩ := by
      intro h; injection h with h1; exact hAA h1.symm
    have hk40 := metaSlot_lt hk
    apply NumDisjoint.within _ _ (hwf.regions_disjoint hrb hra hrr)
    · simp only [Within, Region.range]; omega
    · simp only [Within, Region.range, hav]
      simp only [areaHeader, metaBytes, areaSlots] at *; omega

/-- **An area slot that is no struct of the heap is apart from every field of the heap.** -/
theorem fields_apart_slot (hwf : HeapLayout E H) {a : BitVec 64} (ha : AreaSlot H a)
    (fresh : a ∉ H.metaAddrs ++ H.freeAddrs) {f : Field} (hf : f ∈ H.fields) :
    NumDisjoint f.range (a, metaBytes) := by
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact hwf.slot_static ha (List.mem_append_left _ hs)
  · exact hwf.slot_static ha (List.mem_append_right _ hs)
  · exact NumDisjoint.within (ctxField_within hc) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (hwf.slot_ctx ha).symm
  · unfold HeapState.areaFields at har
    obtain ⟨A', hA', rfl⟩ := List.mem_map.1 har
    exact hwf.slot_area ha hA'
  · unfold HeapState.metaFields at hme
    obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.1 hme
    have hga : g.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem hg)
    have hne : g.addr ≠ a := fun h => fresh (h ▸ hga)
    exact NumDisjoint.within (metaField_within (hwf.struct_low hga) hfg)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.slots_disjoint (hwf.areaSlot_of_issued hga) ha hne)
  · unfold HeapState.freeMetaFields at hfr
    obtain ⟨x, hxm, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem hxm)
    have hne : x.addr ≠ a := fun h => fresh (h ▸ hxa)
    exact NumDisjoint.within (freeField_within (hwf.struct_low hxa) hfx)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.slots_disjoint (hwf.areaSlot_of_issued hxa) ha hne)
  · exact hwf.slot_groupZone ha (List.mem_append_left _ (List.mem_append_left _ hg))
  · exact hwf.slot_groupZone ha (List.mem_append_left _ (List.mem_append_right _ hsl))
  · exact hwf.slot_groupZone ha (List.mem_append_right _ ht)

end HeapLayout

end ProvableZdr.Mallocng
