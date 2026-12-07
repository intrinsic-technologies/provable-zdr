import ProvableZdr.Mallocng.AllocSlot.ExpansionStore
import ProvableZdr.Mallocng.NtfNested

/-! Separation of a group's active-index byte from the other pinned fields. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

private theorem stride_units (g : Meta) : ∃ u, g.stride = 16 * u := by
  unfold Meta.stride
  split
  · refine ⟨g.maplen * 256 - 1, ?_⟩; omega
  · exact ⟨_, rfl⟩

theorem slotStart_aligned {g : Meta} (aligned : g.group.toNat % 16 = 0) (i : Nat) :
    (g.slotStart i).toNat % 16 = 0 := by
  obtain ⟨u, hu⟩ := stride_units g
  simp only [Meta.slotStart, Meta.storage, hu, Nat.mul_assoc, BitVec.toNat_add, BitVec.toNat_ofNat]
  change (((g.group.toNat + 16) % 2^64 + (16 * (u * i)) % 2^64) % 2^64) % 16 = 0
  omega

theorem ptr_aligned {x : Meta} {s : Slot} (aligned : x.group.toNat % 16 = 0) (geom : SlotGeom x s) :
    s.ptr.toNat % 16 = 0 := by
  rw [geom.ptrEq]
  simp only [Meta.storage, BitVec.toNat_add, BitVec.toNat_ofNat]
  change (((x.group.toNat + 16) % 2^64 + (16 * s.offset) % 2^64) % 2^64) % 16 = 0
  omega

theorem end_align {x : Meta} {s : Slot} (aligned : x.group.toNat % 16 = 0) (geom : SlotGeom x s) :
    (HeapState.slotEnd x s.idx).toNat % 16 = 12 := by
  obtain ⟨u, hu⟩ := stride_units x
  have nz : u ≠ 0 := by
    intro z
    have := geom.inSlot.2
    simp [hu, z] at this
  have base := slotStart_aligned aligned s.idx
  simp only [HeapState.slotEnd, hu, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem field_self (f : Field) : Within f.range f.range :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem active_in_zone {H : HeapState} {g : Meta} (member : g ∈ H.metas) :
    (⟨g.group + 8, 1, g.activeByte.setWidth 64⟩ : Field) ∈ H.groupZoneFields :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨g, member, by simp [HeapState.groupFieldsOf]⟩))

private theorem group_plus8 {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) :
    (g.group + 8).toNat = g.group.toNat + 8 := by
  obtain ⟨r, hr, _, lo, high⟩ := Ntf.group_region wf.layout hg
  exact toNat_add_small (c := 8) (by have hl : g.group.toNat + 8 ≤ r.base.toNat + r.len := lo.2; unfold Memory.userLimit at high; omega)

theorem residueSub (p : BitVec 64) (k : Nat) (hk : k ≤ 16) :
    (p - BitVec.ofNat 64 k).toNat % 16 = (p.toNat % 16 + 16 - k) % 16 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)]
  omega

private theorem apart_after8 {a b width : Nat} (ha : 8 < a % 16) (hb : b % 16 = 8)
    (fits : a % 16 + width ≤ 16) : a + width ≤ b ∨ b + 1 ≤ a := by
  by_cases h : a / 16 < b / 16
  · left; omega
  · right; omega

private theorem group_unique {E H g x} (wf : HeapWF E H) (hg : g ∈ H.metas) (hx : x ∈ H.metas)
    (eq : x.group = g.group) : x = g := by
  have ff := HeapState.mem_fields_group (H := H) hx
    (show ⟨x.group, 8, x.addr⟩ ∈ HeapState.groupFieldsOf x by simp [HeapState.groupFieldsOf])
  rcases wf.headerExcl g hg _ ff with same | apart
  · exact wf.layout.meta_unique hg hx (congrArg Field.value same)
  · change x.group.toNat + 8 ≤ g.group.toNat ∨ g.group.toNat + 8 ≤ x.group.toNat at apart
    rw [eq] at apart; omega

theorem groupField_apart {E H g x f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (hx : x ∈ H.metas) (b : BitVec 8) (hf : f ∈ HeapState.groupFieldsOf {x with activeByte := b}) :
    (x = g ∧ f = ⟨g.group + 8, 1, b.setWidth 64⟩) ∨ NumDisjoint f.range (g.group + 8, 1) := by
  have gg := (wf.groupOk g hg).1
  have xa := (wf.groupOk x hx).1
  have g8 := group_plus8 wf hg
  have x8 := group_plus8 wf hx
  simp only [HeapState.groupFieldsOf, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hf
  rcases hf with (rfl | rfl) | ⟨i, _, rfl⟩
  · right
    change x.group.toNat + 8 ≤ (g.group + 8).toNat ∨ (g.group + 8).toNat + 1 ≤ x.group.toNat
    omega
  · by_cases eq : x.group = g.group
    · rw [group_unique wf hg hx eq]
      exact Or.inl ⟨rfl,rfl⟩
    · right
      have ne : x.group.toNat ≠ g.group.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      change (x.group + 8).toNat + 1 ≤ (g.group + 8).toNat ∨ (g.group + 8).toNat + 1 ≤ (x.group + 8).toNat
      omega
  · right
    have residue : (x.slotStart i - 4).toNat % 16 = 12 := by
      have h := residueSub (x.slotStart i) 4 (by decide)
      rw [slotStart_aligned xa i] at h
      exact h
    change (x.slotStart i - 4).toNat + 1 ≤ (g.group + 8).toNat ∨ (g.group + 8).toNat + 1 ≤ (x.slotStart i - 4).toNat
    exact apart_after8 (by omega) (by omega) (by omega)

private theorem slotField_apart {E H g s f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (hs : s ∈ H.slots) (hf : f ∈ HeapState.slotFieldsOf s) : NumDisjoint f.range (g.group + 8, 1) := by
  obtain ⟨x, hx, _, geom⟩ := wf.slotOk s hs
  have pa := ptr_aligned (wf.groupOk x hx).1 geom
  have gg := (wf.groupOk g hg).1
  have g8 := group_plus8 wf hg
  have sub (k : Nat) (hk : k ≤ 16) := residueSub s.ptr k hk
  have a : (s.ptr - 4).toNat % 16 = 12 := by
    have h := sub 4 (by decide)
    rw [pa] at h
    exact h
  have b : (s.ptr - 3).toNat % 16 = 13 := by
    have h := sub 3 (by decide)
    rw [pa] at h
    exact h
  have c : (s.ptr - 2).toNat % 16 = 14 := by
    have h := sub 2 (by decide)
    rw [pa] at h
    exact h
  simp only [HeapState.slotFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    simp only [NumDisjoint, Field.range, g8] <;>
    exact apart_after8 (by omega) (by omega) (by omega)

theorem end_sentinel {x s n} (pos : 0 < HeapState.reservedOf x s n) :
    (HeapState.slotEnd x s.idx - BitVec.ofNat 64 (HeapState.reservedOf x s n)).toNat = s.ptr.toNat + n := by
  let e := HeapState.slotEnd x s.idx
  change 0 < e.toNat - s.ptr.toNat - n at pos
  change (e - BitVec.ofNat 64 (e.toNat - s.ptr.toNat - n)).toNat = _
  have bound := e.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.toNat - s.ptr.toNat - n < 2^64)]
  omega

private theorem tailField_apart {E H g x s f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (hx : x ∈ H.metas) (hs : s ∈ H.slotsOf x.addr) (hf : f ∈ HeapState.tailFieldsOf x s) :
    NumDisjoint f.range (g.group + 8, 1) := by
  have inHeap {q : Field} (hq : q ∈ HeapState.tailFieldsOf x s) : q ∈ H.fields :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨s, hs, hq⟩⟩)
  obtain ⟨liveSlot, owner⟩ := List.mem_filter.mp hs
  have sameOwner : s.owner = x.addr := beq_iff_eq.mp owner
  obtain ⟨y, hy, hyOwner, geom⟩ := wf.slotOk s liveSlot
  have same := wf.layout.meta_unique hx hy (hyOwner.trans sameOwner)
  subst y
  have g8 := group_plus8 wf hg
  have gg := (wf.groupOk g hg).1
  have ptr := ptr_aligned (wf.groupOk x hx).1 geom
  have endMod := end_align (wf.groupOk x hx).1 geom
  let e := HeapState.slotEnd x s.idx
  change e.toNat % 16 = 12 at endMod
  cases occ : s.occ with
  | group a => simp [HeapState.tailFieldsOf, occ] at hf
  | user n =>
    let r := HeapState.reservedOf x s n
    change f ∈ HeapState.tailFieldsOf x s at hf
    simp only [HeapState.tailFieldsOf, occ, List.mem_append] at hf
    rcases hf with first | tail
    · by_cases z : r = 0
      · simp [show HeapState.reservedOf x s n = 0 from z] at first
      have single : f = ⟨e - BitVec.ofNat 64 r, 1, 0⟩ := by simpa [e, r, z] using first
      subst f
      have alloc : (s.ptr,n) ∈ H.allocs := List.mem_filterMap.mpr ⟨s, liveSlot, by simp [occ]⟩
      have header := HeapState.mem_fields_group (H := H) hg
        (show ⟨g.group, 8, g.addr⟩ ∈ HeapState.groupFieldsOf g by simp [HeapState.groupFieldsOf])
      have off := wf.allocsApart _ alloc _ header
      change s.ptr.toNat + n ≤ g.group.toNat ∨ g.group.toNat + 8 ≤ s.ptr.toNat at off
      have atEnd : (e - BitVec.ofNat 64 r).toNat = s.ptr.toNat + n :=
        end_sentinel (by change 0 < r; omega)
      change (e - BitVec.ofNat 64 r).toNat + 1 ≤ (g.group + 8).toNat ∨
        (g.group + 8).toNat + 1 ≤ (e - BitVec.ofNat 64 r).toNat
      rw [atEnd, g8]
      rcases off with left | right
      · left; omega
      · right; omega
    · by_cases long : 5 ≤ r
      · have which : f = ⟨e - 4, 4, BitVec.ofNat 64 r⟩ ∨ f = ⟨e - 5, 1, 0⟩ := by
          simpa only [show 5 ≤ HeapState.reservedOf x s n from long, ite_true, List.mem_cons,
            List.not_mem_nil, or_false] using tail
        have upper := e.isLt
        have off4 : (e - 4).toNat = e.toNat - 4 := by rw [BitVec.toNat_sub]; change (18446744073709551612 + e.toNat) % 2^64 = _; omega
        have off5 : (e - 5).toNat = e.toNat - 5 := by rw [BitVec.toNat_sub]; change (18446744073709551611 + e.toNat) % 2^64 = _; omega
        have mark : (⟨e - 5, 1, 0⟩ : Field) ∈ H.fields := inHeap (by
          simp [HeapState.tailFieldsOf, occ, show 5 ≤ HeapState.reservedOf x s n from long, e])
        have dis := wf.headerExcl g hg _ mark
        have d5 : (e - 5).toNat + 1 ≤ g.group.toNat ∨ g.group.toNat + 8 ≤ (e - 5).toNat := by
          rcases dis with eq | dis
          · exact False.elim (by have h := congrArg Field.width eq; change 1 = 8 at h; omega)
          · exact dis
        rcases which with rfl | rfl <;>
          simp only [NumDisjoint, Field.range, g8, off4, off5] <;>
          rcases d5 with below | above <;> first | (left; omega) | (right; omega)
      · simp [show ¬ 5 ≤ HeapState.reservedOf x s n from long] at tail

/-- Pinned fields outside the group-header list. A change of active byte preserves this list. -/
def otherFields (H : HeapState) : List Field :=
  rodataFields ++ globalFields ++ H.ctxFields ++ H.areaFields ++ H.metaFields ++
    H.freeMetaFields ++ H.slotFields ++ H.tailFields

theorem mem_fields_iff_group_or_other {H : HeapState} {f : Field} :
    f ∈ H.fields ↔ f ∈ H.groupFields ∨ f ∈ otherFields H := by
  simp only [HeapState.fields, otherFields, List.mem_append]
  grind only

/-- No field outside the group headers touches this active-index byte. In particular,
a long tail dword at the byte would put its adjacent sentinel inside the group's back-pointer. -/
theorem otherFields_active_apart {E H g f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (hf : f ∈ otherFields H) : NumDisjoint f.range (g.group + 8, 1) := by
  let active : Field := ⟨g.group + 8, 1, g.activeByte.setWidth 64⟩
  have zone : active ∈ H.groupZoneFields := active_in_zone hg
  obtain ⟨r, hr, ⟨o, kind⟩, lo, high⟩ := wf.groupZone active zone
  have sub : Within (g.group + 8, 1) r.range := ⟨lo, high⟩
  have statics (h : f ∈ rodataFields ++ globalFields) :=
    NumDisjoint.within (field_self f) sub (wf.staticApart r hr f h).symm
  unfold otherFields at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((hs | hs) | hc) | har) | hme) | hfr) | hsl) | ht
  · exact (statics (List.mem_append_left _ hs))
  · exact (statics (List.mem_append_right _ hs))
  · exact (NumDisjoint.within (ctxField_within hc) sub (wf.regionsCtx r hr).symm)
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp har
    obtain ⟨prov, inReg⟩ := wf.areaRegion A hA
    let ar : Region := ⟨A, 4096, prov, .metaArea⟩
    have sep := wf.layout.regions_disjoint (r := ar) inReg hr (by
      intro e; rw [← e] at kind; cases kind)
    exact (NumDisjoint.within (show Within (A, 8) ar.range from ⟨Nat.le_refl _, by
      change A.toNat + 8 ≤ A.toNat + 4096; omega⟩) sub sep)
  · obtain ⟨x, hx, fmem⟩ := List.mem_flatMap.mp hme
    have mbr : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
    exact (NumDisjoint.within (metaField_within (wf.layout.struct_low mbr) fmem) (field_self active)
      (wf.layout.struct_groupZone mbr zone).symm)
  · obtain ⟨x, hx, fmem⟩ := List.mem_flatMap.mp hfr
    have mbr : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_right _ (List.mem_map_of_mem hx)
    exact (NumDisjoint.within (freeField_within (wf.layout.struct_low mbr) fmem) (field_self active)
      (wf.layout.struct_groupZone mbr zone).symm)
  · obtain ⟨s, hs, fmem⟩ := List.mem_flatMap.mp hsl
    exact (slotField_apart wf hg hs fmem)
  · obtain ⟨x, hx, slots⟩ := List.mem_flatMap.mp ht
    obtain ⟨s, hs, tail⟩ := List.mem_flatMap.mp slots
    exact (tailField_apart wf hg hx hs tail)

theorem activeField_exclusive {E H g f} (wf : HeapWF E H) (hg : g ∈ H.metas) (hf : f ∈ H.fields) :
    f = ⟨g.group + 8, 1, g.activeByte.setWidth 64⟩ ∨ NumDisjoint f.range (g.group + 8, 1) := by
  rcases mem_fields_iff_group_or_other.mp hf with header | other
  · obtain ⟨x, hx, fx⟩ := List.mem_flatMap.mp header
    rcases groupField_apart wf hg hx x.activeByte fx with ⟨rfl, eq⟩ | apart
    · exact Or.inl eq
    · exact Or.inr apart
  · exact Or.inr (otherFields_active_apart wf hg other)

end ProvableZdr.Mallocng.AllocSlot
