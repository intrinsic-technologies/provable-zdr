import ProvableZdr.Mallocng.SlotOwnership
import ProvableZdr.Mallocng.AllocSlot.ActiveField

/-! Separation of the three in-band header bytes written by free and enframe. -/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

/-- Geometry shared by an occupied slot and a pointer being framed in a vacant slot. -/
structure SlotHeaderSite (g : Meta) (i : Nat) (p : BitVec 64) : Prop where
  idx : i ≤ g.lastIdx
  aligned : p.toNat % 16 = 0
  start : g.group.toNat + 16 + g.stride * i ≤ p.toNat
  stop : p.toNat + 4 ≤ g.group.toNat + 16 + g.stride * (i + 1)

theorem SlotGeom.headerSite {E H g s} (wf : HeapWF E H) (hg : g ∈ H.metas) (geom : SlotGeom g s) :
    SlotHeaderSite g s.idx s.ptr := by
  obtain ⟨start, stop⟩ := geom.inSlot
  have ptr := geom.ptrNat wf hg
  exact ⟨geom.idxLe, AllocSlot.ptr_aligned (wf.groupOk g hg).1 geom, by omega, by omega⟩

private theorem siteSub {g i p} (site : SlotHeaderSite g i p) :
    (p - 3).toNat = p.toNat - 3 := by
  have := site.start
  bv_omega

private theorem earlyResidue {a : BitVec 64} {width g i p} (site : SlotHeaderSite g i p)
    (early : a.toNat % 16 + width ≤ 13) : NumDisjoint (a, width) (p - 3, 3) := by
  have := site.aligned
  have := site.start
  simp only [NumDisjoint, siteSub site]
  by_cases lt : a.toNat / 16 < p.toNat / 16
  · left; omega
  · right; omega

private theorem candidateContains {g i p} (site : SlotHeaderSite g i p) {x : Nat}
    (lo : p.toNat - 3 ≤ x) (hi : x < p.toNat) : g.slotContains i x := by
  have := site.start
  have := site.stop
  unfold Meta.slotContains; omega

/-- Every retained field misses the header. For allocation retain all slots and supply
the index's vacancy. For free retain the slots left after deleting the user pointer. -/
theorem HeapWF.slotHeaderApart {E H g i p} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (site : SlotHeaderSite g i p)
    (own : ∀ s ∈ H.slots, g.addr = s.owner → i = s.idx → s.ptr.toNat = p.toNat)
    {slots : List Slot} (sub : ∀ s ∈ slots, s ∈ H.slots)
    (skip : ∀ s ∈ slots, g.addr = s.owner → i ≠ s.idx) :
    ∀ f ∈ ({ H with slots := slots } : HeapState).fields, NumDisjoint f.range (p - 3, 3) := by
  have p3 := siteSub site
  have pa := site.aligned
  have ps := site.start
  have pe := site.stop
  have endLe : g.stride * (i + 1) ≤ g.stride * (g.lastIdx + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ site.idx)
  obtain ⟨root, _, prov, reg, incl⟩ := wf.groupRoot g hg
  let r : Region := ⟨root.group, root.maplen * 4096, prov, .group root.addr⟩
  have inRegion : Within (p - 3, 3) r.range := Within.trans (by
    simp only [Within, Meta.extent, p3]; omega : Within (p - 3, 3) g.extent) incl
  have separated {q : Region} (hq : q ∈ H.regions) (kind : q.kind = .metaArea) :
      NumDisjoint q.range r.range := wf.layout.regions_disjoint hq reg (by intro eq; rw [eq] at kind; cases kind)
  have metaApart {a : BitVec 64} (addr : a ∈ H.metaAddrs ++ H.freeAddrs) {f : Field}
      (field : Within f.range (a, metaBytes)) : NumDisjoint f.range (p - 3, 3) := by
    obtain ⟨q, hq, kind, win, _⟩ := wf.layout.struct_within addr
    exact NumDisjoint.within (Within.trans field win) inRegion (separated hq kind)
  have impossible {s h x} (hs : s ∈ slots) (hh : h ∈ H.metas) (owner : h.addr = s.owner)
      (geom : SlotGeom h s) (lo : p.toNat - 3 ≤ x) (hi : x < p.toNat) (cell : h.slotContains s.idx x)
      (terminal : x < s.ptr.toNat ∨ ∃ n, s.occ = .user n) : False := by
    obtain ⟨rfl, eq⟩ := wf.headerByte_owner hg site.idx (candidateContains site lo hi) hi own hh
      (sub s hs) owner geom cell terminal
    exact skip s hs owner eq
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
    have addr : h.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hh)
    exact metaApart addr (metaField_within (wf.layout.struct_low addr) field)
  · obtain ⟨a, ha, field⟩ := List.mem_flatMap.mp free
    have addr : a.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_right _ (List.mem_map_of_mem ha)
    exact metaApart addr (freeField_within (wf.layout.struct_low addr) field)
  · obtain ⟨h, hh, field⟩ := List.mem_flatMap.mp group
    have al := (wf.groupOk h hh).1
    simp only [HeapState.groupFieldsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at field
    rcases field with (rfl | rfl) | ⟨j, _, rfl⟩
    · exact earlyResidue site (by dsimp only; omega)
    · apply earlyResidue site
      have e := wf.extentLow hh
      have a8 : (h.group + 8).toNat = h.group.toNat + 8 := toNat_add_small (c := 8) (by
        unfold Memory.userLimit at e; omega)
      dsimp only; rw [a8]; omega
    · apply earlyResidue site
      have mod := AllocSlot.residueSub (h.slotStart j) 4 (by decide)
      rw [AllocSlot.slotStart_aligned al] at mod
      change (h.slotStart j - 4).toNat % 16 = 12 at mod
      change (h.slotStart j - 4).toNat % 16 + 1 ≤ 13
      omega
  · obtain ⟨s, hs, field⟩ := List.mem_flatMap.mp slot
    obtain ⟨h, hh, owner, geom⟩ := wf.slotOk s (sub s hs)
    have other := geom.headerSite wf hh
    have sa := other.aligned
    have ss := other.start
    have ne : s.ptr.toNat ≠ p.toNat := by
      intro eq
      apply impossible hs hh owner geom (x := p.toNat - 1) (by omega) (by omega)
      · exact candidateContains other (by omega) (by omega)
      · exact .inl (by omega)
    have sub4 : (s.ptr - 4).toNat = s.ptr.toNat - 4 := by bv_omega
    have sub3 := siteSub other
    have sub2 : (s.ptr - 2).toNat = s.ptr.toNat - 2 := by bv_omega
    simp only [HeapState.slotFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at field
    rcases field with rfl | rfl | rfl <;> simp only [Field.range, NumDisjoint, sub4, sub3, sub2, p3] <;> omega
  · obtain ⟨h, hh, groupTail⟩ := List.mem_flatMap.mp tail
    obtain ⟨s, hs, field⟩ := List.mem_flatMap.mp groupTail
    obtain ⟨ins, owner⟩ := List.mem_filter.mp hs
    obtain ⟨q, hq, addr, geom⟩ := wf.slotOk s (sub s ins)
    have same := wf.layout.meta_unique hh hq (addr.trans (beq_iff_eq.mp owner))
    subst q
    have other := geom.headerSite wf hh
    have al := (wf.groupOk h hh).1
    have mod := AllocSlot.end_align al geom
    cases occ : s.occ with
    | group => simp [HeapState.tailFieldsOf, occ] at field
    | user n =>
      simp only [HeapState.tailFieldsOf, occ, List.mem_append] at field
      rcases field with first | last
      · split at first
        · cases first
        · rename_i nz
          obtain rfl := List.mem_singleton.mp first
          have endAt := AllocSlot.end_sentinel (Nat.pos_of_ne_zero nz)
          simp only [NumDisjoint, Field.range, endAt, p3]
          apply Classical.byContradiction
          intro overlap
          have cell : h.slotContains s.idx (s.ptr.toNat + n) := by
            have length := (geom.user n occ).1
            have ptr := geom.ptrNat wf hh
            have start := other.start
            unfold Meta.slotContains; omega
          exact impossible ins hh addr geom (by omega) (by omega) cell (.inr ⟨_, occ⟩)
      · split at last
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
          rcases last with rfl | rfl
          · apply earlyResidue site
            have e := AllocSlot.residueSub (HeapState.slotEnd h s.idx) 4 (by decide)
            rw [mod] at e
            change (HeapState.slotEnd h s.idx - 4).toNat % 16 = 8 at e
            change (HeapState.slotEnd h s.idx - 4).toNat % 16 + 4 ≤ 13
            omega
          · apply earlyResidue site
            have e := AllocSlot.residueSub (HeapState.slotEnd h s.idx) 5 (by decide)
            rw [mod] at e
            change (HeapState.slotEnd h s.idx - 5).toNat % 16 = 7 at e
            change (HeapState.slotEnd h s.idx - 5).toNat % 16 + 1 ≤ 13
            omega
        · cases last

/-- A2's header stores after filtering the live slots at the freed pointer. -/
theorem HeapWF.freeHeaderApart {E H s n} (wf : HeapWF E H) (hs : s ∈ H.slots)
    (live : s.occ = .user n) :
    ∀ f ∈ ({ H with slots := H.slots.filter fun t => !(t.ptr == s.ptr &&
      (match t.occ with | .user _ => true | .group _ => false)) } : HeapState).fields,
      NumDisjoint f.range (s.ptr - 3, 3) := by
  obtain ⟨g, hg, owner, geom⟩ := wf.slotOk s hs
  have unique {t} (ht : t ∈ H.slots) (ho : g.addr = t.owner) (idx : s.idx = t.idx) : s = t :=
    inj_of_nodup_map wf.slotKeys hs ht (Prod.ext (owner.symm.trans ho) idx)
  apply wf.slotHeaderApart hg (geom.headerSite wf hg)
    (fun t ht ho hi => (unique ht ho hi) ▸ rfl) (fun t ht => (List.mem_filter.mp ht).1)
  intro t ht ho hi
  obtain rfl := unique (List.mem_filter.mp ht).1 ho hi
  have keep := (List.mem_filter.mp ht).2
  simp [live] at keep

/-- Enframing an unoccupied index preserves every existing heap field through its header stores. -/
theorem HeapWF.vacantHeaderApart {E H g i p} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (site : SlotHeaderSite g i p) (vacant : ∀ s ∈ H.slots, g.addr = s.owner → i ≠ s.idx) :
    ∀ f ∈ H.fields, NumDisjoint f.range (p - 3, 3) :=
  wf.slotHeaderApart hg site (fun s hs ho hi => (vacant s hs ho hi).elim) (fun _ hs => hs) vacant

end ProvableZdr.Mallocng
