import ProvableZdr.Mallocng.NtfRelFacts

/-! The mapped ancestor of a group covers its storage, in-band fields and live allocations. -/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

/-- All bytes occupied by a group, including its header and its last slot. -/
def Meta.extent (g : Meta) : Range := (g.group, 16 + g.stride * (g.lastIdx + 1))

/-- Following a nested group's enclosing slot ends in a mapping owned by a live meta. -/
theorem HeapWF.groupRoot {E H} (wf : HeapWF E H) (g : Meta) (hg : g ∈ H.metas) :
    ∃ root ∈ H.metas, ∃ prov, (⟨root.group, root.maplen * 4096, prov, .group root.addr⟩ : Region) ∈
      H.regions ∧ Within g.extent (root.group, root.maplen * 4096) := by
  by_cases mapped : g.maplen ≠ 0
  · obtain ⟨⟨prov, hr⟩, _, fits⟩ := (wf.groupOk g hg).2.1 mapped
    exact ⟨g, hg, prov, hr, Nat.le_refl _, Nat.add_le_add_left fits _⟩
  · obtain ⟨s, hs, _, ptr, p, hp, owner, sc, fits⟩ := (wf.groupOk g hg).2.2 (by omega)
    obtain ⟨q, hq, addr, geom⟩ := wf.slotOk s hs
    have eq := wf.layout.meta_unique hp hq (addr.trans owner.symm)
    subst q
    obtain ⟨root, hr, prov, reg, lo, hi⟩ := wf.groupRoot p hp
    change root.group.toNat ≤ p.group.toNat at lo
    change p.group.toNat + (16 + p.stride * (p.lastIdx + 1)) ≤ root.group.toNat + root.maplen * 4096 at hi
    have low := wf.regionsLow _ reg
    change root.group.toNat + root.maplen * 4096 ≤ Memory.userLimit at low
    have ub : p.stride * (s.idx + 1) ≤ p.stride * (p.lastIdx + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ geom.idxLe)
    have ps : p.storage.toNat = p.group.toNat + 16 := toNat_add_small (c := 16) (by
      unfold Memory.userLimit at low; omega)
    have pg : g.group.toNat = p.group.toNat + 16 + 16 * s.offset := by
      rw [← ptr, geom.ptrEq, toNat_add_small (by rw [ps]; unfold Memory.userLimit at low; omega), ps]
    exact ⟨root, hr, prov, reg, by change root.group.toNat ≤ g.group.toNat; omega,
      by change g.group.toNat + (16 + g.stride * (g.lastIdx + 1)) ≤ _; dsimp only; omega⟩
termination_by 64 - g.sc
decreasing_by have := Nat.mod_lt (p.word.toNat / 64) (by decide : 0 < 64); unfold Meta.sc at *; omega

theorem HeapWF.extentLow {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) :
    g.group.toNat + (16 + g.stride * (g.lastIdx + 1)) ≤ Memory.userLimit := by
  obtain ⟨root, _, prov, reg, _, bound⟩ := wf.groupRoot g hg
  exact Nat.le_trans bound (wf.regionsLow _ reg)

theorem HeapWF.slotStartNat {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) {i : Nat}
    (idx : i ≤ g.lastIdx + 1) :
    (g.slotStart i).toNat = g.group.toNat + 16 + g.stride * i := by
  have high := wf.extentLow hg
  have upper := Nat.mul_le_mul_left g.stride idx
  unfold Memory.userLimit at high
  have base : g.storage.toNat = g.group.toNat + 16 := toNat_add_small (c := 16) (by omega)
  rw [Meta.slotStart, toNat_add_small (by rw [base]; omega), base]

theorem SlotGeom.ptrNat {E H g s} (wf : HeapWF E H) (hg : g ∈ H.metas) (geom : SlotGeom g s) :
    s.ptr.toNat = g.group.toNat + 16 + 16 * s.offset := by
  have high := wf.extentLow hg
  have upper : g.stride * (s.idx + 1) ≤ g.stride * (g.lastIdx + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ geom.idxLe)
  have bound := geom.inSlot.2
  unfold Memory.userLimit at high
  have base : g.storage.toNat = g.group.toNat + 16 := toNat_add_small (c := 16) (by omega)
  rw [geom.ptrEq, toNat_add_small (by rw [base]; omega), base]

theorem SlotGeom.endNat {E H g s} (wf : HeapWF E H) (hg : g ∈ H.metas) (geom : SlotGeom g s) :
    (HeapState.slotEnd g s.idx).toNat = g.group.toNat + 16 + g.stride * (s.idx + 1) - 4 := by
  have high := wf.extentLow hg
  have upper : g.stride * (s.idx + 1) ≤ g.stride * (g.lastIdx + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ geom.idxLe)
  have start := geom.inSlot.1
  have bound := geom.inSlot.2
  rw [Nat.mul_succ g.stride s.idx] at bound upper ⊢
  have base := wf.slotStartNat hg (Nat.le_trans geom.idxLe (Nat.le_succ _))
  unfold Memory.userLimit at high
  rw [HeapState.slotEnd, toNat_add_small (by rw [base]; omega), base]
  omega

theorem SlotGeom.userWithin {E H g s n} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (geom : SlotGeom g s) (live : s.occ = .user n) : Within (s.ptr, n) g.extent := by
  have upper : g.stride * (s.idx + 1) ≤ g.stride * (g.lastIdx + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ geom.idxLe)
  have fits := (geom.user n live).1
  simp only [Within, Meta.extent, geom.ptrNat wf hg]
  omega

private theorem subNat {p : BitVec 64} {n : Nat} (fits : n ≤ p.toNat) :
    (p - BitVec.ofNat 64 n).toNat = p.toNat - n := by
  have hi := p.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  omega

theorem HeapWF.groupFieldWithin {E H g f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (hf : f ∈ HeapState.groupFieldsOf g) : Within f.range g.extent := by
  have hi := wf.extentLow hg
  unfold Memory.userLimit at hi
  simp only [HeapState.groupFieldsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hf
  rcases hf with (rfl | rfl) | ⟨i, idx, rfl⟩
  · simp [Within, Field.range, Meta.extent] <;> omega
  · have e := toNat_add_small (a := g.group) (c := 8) (by omega)
    simp only [Within, Field.range, Meta.extent]; change (g.group + 8).toNat = _ at e
    rw [e]; omega
  · have st := wf.slotStartNat hg (show i ≤ g.lastIdx + 1 by omega)
    have bound := Nat.mul_le_mul_left g.stride (show i ≤ g.lastIdx + 1 by omega)
    have sub := subNat (p := g.slotStart i) (n := 4) (by omega)
    simp only [Within, Field.range, Meta.extent]
    change (g.slotStart i - 4).toNat = _ at sub
    rw [sub, st]; omega

theorem SlotGeom.headerWithin {E H g s f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (geom : SlotGeom g s) (hf : f ∈ HeapState.slotFieldsOf s) : Within f.range g.extent := by
  have ptr := geom.ptrNat wf hg
  have upper : g.stride * (s.idx + 1) ≤ g.stride * (g.lastIdx + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ geom.idxLe)
  have bound := geom.inSlot.2
  simp only [HeapState.slotFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
  have sub4 : (s.ptr - 4).toNat = s.ptr.toNat - 4 := subNat (n := 4) (by omega)
  have sub3 : (s.ptr - 3).toNat = s.ptr.toNat - 3 := subNat (n := 3) (by omega)
  have sub2 : (s.ptr - 2).toNat = s.ptr.toNat - 2 := subNat (n := 2) (by omega)
  rcases hf with rfl | rfl | rfl <;> simp only [Within, Field.range, Meta.extent, sub4, sub3, sub2] <;> omega

theorem SlotGeom.tailWithin {E H g s f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (geom : SlotGeom g s) (hf : f ∈ HeapState.tailFieldsOf g s) : Within f.range g.extent := by
  have ptr := geom.ptrNat wf hg
  have e := geom.endNat wf hg
  have upper : g.stride * (s.idx + 1) ≤ g.stride * (g.lastIdx + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ geom.idxLe)
  have bound := geom.inSlot.2
  cases occ : s.occ with
  | group => simp [HeapState.tailFieldsOf, occ] at hf
  | user n =>
    let r := HeapState.reservedOf g s n
    have res : r = (HeapState.slotEnd g s.idx).toNat - s.ptr.toNat - n := rfl
    simp only [HeapState.tailFieldsOf, occ, List.mem_append] at hf
    rcases hf with first | last
    · split at first
      · cases first
      · obtain rfl := List.mem_singleton.mp first
        have sub := subNat (p := HeapState.slotEnd g s.idx) (n := r) (by omega)
        change Within (HeapState.slotEnd g s.idx - BitVec.ofNat 64 r, 1) g.extent
        simp only [Within, Meta.extent, sub]; omega
    · split at last
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
        let endPtr := HeapState.slotEnd g s.idx
        have sub4 : (endPtr - 4).toNat = endPtr.toNat - 4 := subNat (n := 4) (by dsimp [endPtr]; omega)
        have sub5 : (endPtr - 5).toNat = endPtr.toNat - 5 := subNat (n := 5) (by dsimp [endPtr]; omega)
        dsimp only [endPtr] at sub4 sub5
        rcases last with rfl | rfl <;> simp only [Within, Field.range, Meta.extent, sub4, sub5] <;> omega
      · cases last

/-- Each group-zone field belongs to a concrete live group's extent. -/
theorem HeapWF.fieldExtent {E H f} (wf : HeapWF E H) (hf : f ∈ H.groupZoneFields) :
    ∃ g ∈ H.metas, Within f.range g.extent := by
  rcases List.mem_append.mp hf with gs | tail
  · rcases List.mem_append.mp gs with group | slot
    · obtain ⟨g, hg, gf⟩ := List.mem_flatMap.mp group
      exact ⟨g, hg, wf.groupFieldWithin hg gf⟩
    · obtain ⟨s, hs, sf⟩ := List.mem_flatMap.mp slot
      obtain ⟨g, hg, _, geom⟩ := wf.slotOk s hs
      exact ⟨g, hg, geom.headerWithin wf hg sf⟩
  · obtain ⟨g, hg, ts⟩ := List.mem_flatMap.mp tail
    obtain ⟨s, hs, tf⟩ := List.mem_flatMap.mp ts
    obtain ⟨ins, owner⟩ := List.mem_filter.mp hs
    obtain ⟨x, hx, addr, geom⟩ := wf.slotOk s ins
    have eq := wf.layout.meta_unique hg hx (addr.trans (beq_iff_eq.mp owner))
    subst x
    exact ⟨g, hg, geom.tailWithin wf hg tf⟩

end ProvableZdr.Mallocng
