import ProvableZdr.Mallocng.SlotHeader

/-! Memory available for a user buffer and its in-band fields at a vacant index. -/

namespace ProvableZdr.Mallocng
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

/-- A writable range between the two permanent check bytes of a slot. The first
three bytes can precede its nominal start. Empty ranges still have an interior address. -/
structure SlotInterior (g : Meta) (i : Nat) (w : Range) : Prop where
  start : g.group.toNat + 16 + g.stride * i ≤ w.1.toNat + 3
  stop : w.1.toNat + max 1 w.2 + 4 ≤ g.group.toNat + 16 + g.stride * (i + 1)

private theorem apartByByte {a b : Range}
    (miss : ∀ x, a.1.toNat ≤ x → x < a.1.toNat + max 1 a.2 →
      b.1.toNat ≤ x → x < b.1.toNat + max 1 b.2 → False) : NumDisjoint a b := by
  unfold NumDisjoint
  apply Classical.byContradiction
  intro notApart
  exact miss (max a.1.toNat b.1.toNat) (by omega) (by omega) (by omega) (by omega)

private theorem SlotInterior.contains {g i w} (site : SlotInterior g i w) {x : Nat}
    (lo : w.1.toNat ≤ x) (hi : x < w.1.toNat + max 1 w.2) :
    g.slotContains i x ∧ x + 4 < g.group.toNat + 16 + g.stride * (i + 1) := by
  obtain ⟨start, stop⟩ := site
  unfold Meta.slotContains; omega

private theorem vacant_misses_slot {E H g i x} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (idx : i ≤ g.lastIdx) (cell : g.slotContains i x)
    (vacant : ∀ s ∈ H.slots, g.addr = s.owner → i ≠ s.idx)
    {h s} (hh : h ∈ H.metas) (hs : s ∈ H.slots) (owner : h.addr = s.owner)
    (geom : SlotGeom h s) (other : h.slotContains s.idx x)
    (stop : x < s.ptr.toNat ∨ ∃ n, s.occ = .user n) : False := by
  obtain ⟨rfl, eq⟩ := wf.headerByte_owner (p := x+1) hg idx cell (by omega)
    (fun s hs owner same => (vacant s hs owner same).elim) hh hs owner geom other stop
  exact vacant s hs owner eq

/-- Previous user buffers, including zero-length allocations, are disjoint from the
interior available for a new pointer, buffer, or tail. -/
theorem HeapWF.vacantRangeAllocs {E H g i w} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (idx : i ≤ g.lastIdx) (site : SlotInterior g i w)
    (vacant : ∀ s ∈ H.slots, g.addr = s.owner → i ≠ s.idx) :
    ∀ a ∈ H.allocs, NumDisjoint a w := by
  intro a ha
  obtain ⟨s, hs, occ⟩ := List.mem_filterMap.mp ha
  obtain ⟨h, hh, owner, geom⟩ := wf.slotOk s hs
  cases live : s.occ with
  | group => simp [live] at occ
  | user n =>
    simp only [live, Option.some.injEq] at occ
    subst a
    apply apartByByte
    intro x lo hi wl wh
    have ptr := geom.ptrNat wf hh
    have fits := (geom.user n live).1
    obtain ⟨first, bound⟩ := geom.inSlot
    apply vacant_misses_slot wf hg idx (site.contains wl wh).1 vacant hh hs owner geom _ (.inr ⟨n, live⟩)
    dsimp only at lo hi
    unfold Meta.slotContains; omega

private theorem vacant_misses_header {E H g i x} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (idx : i ≤ g.lastIdx) (cell : g.slotContains i x)
    (beforeEnd : x + 4 < g.group.toNat + 16 + g.stride * (i + 1))
    (vacant : ∀ s ∈ H.slots, g.addr = s.owner → i ≠ s.idx)
    {s} (hs : s ∈ H.slots) (lo : s.ptr.toNat ≤ x + 4) (hi : x < s.ptr.toNat) : False := by
  obtain ⟨h, hh, owner, geom⟩ := wf.slotOk s hs
  have ptr := geom.ptrNat wf hh
  obtain ⟨first, last⟩ := geom.inSlot
  by_cases past : h.group.toNat + 16 + h.stride * s.idx ≤ x + 3
  · apply vacant_misses_slot wf hg idx cell vacant hh hs owner geom _ (.inl hi)
    unfold Meta.slotContains; omega
  · have bound := wf.slotStartNat hh (Nat.le_trans geom.idxLe (Nat.le_succ _))
    have atCheck : (h.slotStart s.idx - 4).toNat = x := by bv_omega
    have field : (⟨h.slotStart s.idx - 4, 1, 0⟩ : Field) ∈ HeapState.groupFieldsOf h := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨s.idx, List.mem_range.mpr (by have := geom.idxLe; omega), rfl⟩
    exact wf.vacant_group_field hg idx cell beforeEnd vacant hh field (by dsimp only; rw [atCheck]; omega)

private theorem vacant_misses_tail {E H g i x} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (idx : i ≤ g.lastIdx) (cell : g.slotContains i x)
    (vacant : ∀ s ∈ H.slots, g.addr = s.owner → i ≠ s.idx)
    {h s f} (hh : h ∈ H.metas) (hs : s ∈ H.slotsOf h.addr)
    (hf : f ∈ HeapState.tailFieldsOf h s) (lo : f.addr.toNat ≤ x)
    (hi : x < f.addr.toNat + max 1 f.width) : False := by
  obtain ⟨ins, owner⟩ := List.mem_filter.mp hs
  obtain ⟨q, hq, addr, geom⟩ := wf.slotOk s ins
  have same := wf.layout.meta_unique hh hq (addr.trans (beq_iff_eq.mp owner))
  subst q
  cases live : s.occ with
  | group => simp [HeapState.tailFieldsOf, live] at hf
  | user n =>
    have stop := geom.endNat wf hh
    have ptr := geom.ptrNat wf hh
    obtain ⟨first, last⟩ := geom.inSlot
    have fits := (geom.user n live).1
    apply vacant_misses_slot wf hg idx cell vacant hh ins addr geom _ (.inr ⟨n, live⟩)
    unfold Meta.slotContains
    simp only [HeapState.tailFieldsOf, live, List.mem_append] at hf
    rcases hf with check | length
    · split at check
      · contradiction
      · rename_i nz
        obtain rfl := List.mem_singleton.mp check
        have eq := AllocSlot.end_sentinel (Nat.pos_of_ne_zero nz)
        dsimp only at lo hi; rw [eq] at lo hi; omega
    · split at length
      · rename_i large
        have reserve : 5 ≤ (HeapState.slotEnd h s.idx).toNat - s.ptr.toNat - n := large
        have sub4 : (HeapState.slotEnd h s.idx - 4).toNat = (HeapState.slotEnd h s.idx).toNat - 4 := by bv_omega
        have sub5 : (HeapState.slotEnd h s.idx - 5).toNat = (HeapState.slotEnd h s.idx).toNat - 5 := by bv_omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at length
        rcases length with rfl | rfl <;> dsimp only at lo hi <;> omega
      · contradiction

/-- All fields pinned by the old heap survive arbitrary stores to the interior of
the selected vacant index. This applies to the payload as well as the offset and tail. -/
theorem HeapWF.vacantRangeApart {E H g i w} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (idx : i ≤ g.lastIdx) (site : SlotInterior g i w)
    (vacant : ∀ s ∈ H.slots, g.addr = s.owner → i ≠ s.idx) :
    ∀ f ∈ H.fields, NumDisjoint f.range w := by
  obtain ⟨root, _, prov, reg, incl⟩ := wf.groupRoot g hg
  let r : Region := ⟨root.group, root.maplen * 4096, prov, .group root.addr⟩
  have inRegion : Within w r.range := Within.trans (by
    obtain ⟨start, stop⟩ := site
    have endLe : g.stride * (i + 1) ≤ g.stride * (g.lastIdx + 1) :=
      Nat.mul_le_mul_left g.stride (Nat.succ_le_succ idx)
    simp only [Within, Meta.extent]; omega : Within w g.extent) incl
  have separated {q : Region} (hq : q ∈ H.regions) (kind : q.kind = .metaArea) :
      NumDisjoint q.range r.range := wf.layout.regions_disjoint hq reg (by intro eq; rw [eq] at kind; cases kind)
  have metaApart {a : BitVec 64} (addr : a ∈ H.metaAddrs ++ H.freeAddrs) {f : Field}
      (field : Within f.range (a, metaBytes)) : NumDisjoint f.range w := by
    obtain ⟨q, hq, kind, win, _⟩ := wf.layout.struct_within addr
    exact NumDisjoint.within (Within.trans field win) inRegion (separated hq kind)
  intro f hf
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf
  rcases hf with (((((((stat | glob) | ctx) | area) | inMeta) | free) | group) | slot) | tail
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ inRegion
      (wf.staticApart r reg f (List.mem_append_left _ stat)).symm
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ inRegion
      (wf.staticApart r reg f (List.mem_append_right _ glob)).symm
  · exact NumDisjoint.within (ctxField_within ctx) inRegion (wf.regionsCtx r reg).symm
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp area
    obtain ⟨pr, hq⟩ := wf.areaRegion A hA
    exact NumDisjoint.within (show Within (A, 8) (A, 4096) by simp [Within]) inRegion (separated hq rfl)
  · obtain ⟨h, hh, field⟩ := List.mem_flatMap.mp inMeta
    exact metaApart (List.mem_append_left _ (List.mem_map_of_mem hh)) (metaField_within
      (wf.layout.struct_low (List.mem_append_left _ (List.mem_map_of_mem hh))) field)
  · obtain ⟨a, ha, field⟩ := List.mem_flatMap.mp free
    exact metaApart (List.mem_append_right _ (List.mem_map_of_mem ha)) (freeField_within
      (wf.layout.struct_low (List.mem_append_right _ (List.mem_map_of_mem ha))) field)
  · obtain ⟨h, hh, field⟩ := List.mem_flatMap.mp group
    apply apartByByte
    intro x lo hi wl wh
    obtain ⟨cell, last⟩ := site.contains wl wh
    apply wf.vacant_group_field hg idx cell last vacant hh field
    have width : 0 < f.width := by
      simp only [HeapState.groupFieldsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at field
      rcases field with (rfl | rfl) | ⟨_, _, rfl⟩ <;> exact Nat.zero_lt_succ _
    exact ⟨lo, (by change x < f.addr.toNat + max 1 f.width at hi; omega)⟩
  · obtain ⟨s, hs, field⟩ := List.mem_flatMap.mp slot
    apply apartByByte
    intro x lo hi wl wh
    obtain ⟨cell, last⟩ := site.contains wl wh
    obtain ⟨h, hh, owner, geom⟩ := wf.slotOk s hs
    have start := (geom.headerSite wf hh).start
    have sub4 : (s.ptr - 4).toNat = s.ptr.toNat - 4 := by bv_omega
    have sub3 : (s.ptr - 3).toNat = s.ptr.toNat - 3 := by bv_omega
    have sub2 : (s.ptr - 2).toNat = s.ptr.toNat - 2 := by bv_omega
    apply vacant_misses_header wf hg idx cell last vacant hs
    all_goals
      simp only [HeapState.slotFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at field
      rcases field with rfl | rfl | rfl <;> dsimp only [Field.range] at lo hi <;> omega
  · obtain ⟨h, hh, rows⟩ := List.mem_flatMap.mp tail
    obtain ⟨s, hs, field⟩ := List.mem_flatMap.mp rows
    exact apartByByte fun x lo hi wl wh =>
      vacant_misses_tail wf hg idx (site.contains wl wh).1 vacant hh hs field lo hi

end ProvableZdr.Mallocng
