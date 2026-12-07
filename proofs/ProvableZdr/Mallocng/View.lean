import ProvableZdr.Mallocng.Inv

/-!
# The heap invariant gives `get_meta`'s view

`HeapInv.slotView`: for every occupied slot `s` of `H`, `HeapInv E m H` gives
`SlotView m H.ctx.secret g s.ptr s.idx s.offset s.hdr` for its meta `g`: the precondition of the
`get_meta` and `__malloc_allzerop` contracts. So those contracts hold at every pointer `free`
receives (a live allocation) and every nested group `free_group` releases.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs

namespace HeapState

variable {H : HeapState} {f : Field}

theorem mem_fields_meta {g : Meta} (hg : g ∈ H.metas) (hf : f ∈ metaFieldsOf g) :
    f ∈ H.fields := by
  unfold fields metaFields
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right; exact List.mem_flatMap.2 ⟨g, hg, hf⟩

theorem mem_fields_group {g : Meta} (hg : g ∈ H.metas) (hf : f ∈ groupFieldsOf g) :
    f ∈ H.fields := by
  unfold fields groupFields
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right; exact List.mem_flatMap.2 ⟨g, hg, hf⟩

theorem mem_fields_slot {s : Slot} (hs : s ∈ H.slots) (hf : f ∈ slotFieldsOf s) :
    f ∈ H.fields := by
  unfold fields slotFields
  apply List.mem_append_left; apply List.mem_append_right; exact List.mem_flatMap.2 ⟨s, hs, hf⟩

theorem mem_fields_area {A : BitVec 64} (hA : A ∈ H.areas) :
    (⟨A, 8, H.ctx.secret⟩ : Field) ∈ H.fields := by
  unfold fields areaFields
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right; exact List.mem_map.2 ⟨A, hA, rfl⟩

theorem mem_fields_secret : ctxField 0x0 8 H.ctx.secret ∈ H.fields := by
  unfold fields ctxFields
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right; apply List.mem_append_left; apply List.mem_append_left; exact List.mem_cons_self

theorem mem_fields_class {i : Nat} (hi : i < 48) :
    (⟨sizeClassesAddr + BitVec.ofNat 64 (2 * i), 2, BitVec.ofNat 64 (sizeClass i)⟩ : Field) ∈
      H.fields := by
  unfold fields rodataFields
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

end HeapState

theorem setWidth_hdr (h : BitVec 8) : (h.setWidth 64).setWidth 8 = h := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := h.isLt
  omega

theorem setWidth_off {n : Nat} (_h : n < 65536) :
    (BitVec.ofNat 64 n).setWidth 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem setWidth_class {n : Nat} : (BitVec.ofNat 64 n).setWidth 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem setWidth_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- **`HeapInv` gives `get_meta`'s view of every occupied slot.** -/
theorem HeapInv.slotView {E : HeapEnv} {m : KernelData} {H : HeapState} (h : HeapInv E m H)
    {s : Slot} (hs : s ∈ H.slots) :
    ∃ g ∈ H.metas, g.addr = s.owner ∧
      SlotView m H.ctx.secret g s.ptr s.idx s.offset s.hdr := by
  obtain ⟨wf, mem, -⟩ := h
  obtain ⟨g, hg, hga, geom⟩ := wf.slotOk s hs
  refine ⟨g, hg, hga, ?_⟩
  have F := mem.fields
  have fm : ∀ f ∈ HeapState.metaFieldsOf g, f.Holds m := fun f hf => F f (HeapState.mem_fields_meta hg hf)
  have fg : ∀ f ∈ HeapState.groupFieldsOf g, f.Holds m :=
    fun f hf => F f (HeapState.mem_fields_group hg hf)
  have fs : ∀ f ∈ HeapState.slotFieldsOf s, f.Holds m :=
    fun f hf => F f (HeapState.mem_fields_slot hs hf)
  obtain ⟨hlast, hsc, -, -, -⟩ := wf.metaOk g hg
  obtain ⟨halign, -, -⟩ := wf.groupOk g hg
  obtain ⟨A, hA, k, hk, hgaddr, -⟩ :=
    wf.issued g.addr (List.mem_append_left _ (List.mem_map_of_mem hg))
  have hAal := wf.areaAligned A hA
  have harea : g.addr &&& 0xfffffffffffff000 = A := by
    rw [hgaddr]; exact metaSlot_page hAal hk
  have h4 : Readable m (s.ptr - 4) 1 ∧ memLoad m (s.ptr - 4) 8 = (0 : BitVec 64).setWidth 8 :=
    fs ⟨s.ptr - 4, 1, 0⟩ (by simp [HeapState.slotFieldsOf])
  have h3 : Readable m (s.ptr - 3) 1 ∧ memLoad m (s.ptr - 3) 8 = (s.hdr.setWidth 64).setWidth 8 :=
    fs ⟨s.ptr - 3, 1, s.hdr.setWidth 64⟩ (by simp [HeapState.slotFieldsOf])
  have h2 : Readable m (s.ptr - 2) 2 ∧
      memLoad m (s.ptr - 2) 16 = (BitVec.ofNat 64 s.offset).setWidth 16 :=
    fs ⟨s.ptr - 2, 2, BitVec.ofNat 64 s.offset⟩ (by simp [HeapState.slotFieldsOf])
  have hb : Readable m g.group 8 ∧ memLoad m g.group 64 = g.addr.setWidth 64 :=
    fg ⟨g.group, 8, g.addr⟩ (by simp [HeapState.groupFieldsOf])
  have hmp : Readable m (g.addr + 16) 8 ∧ memLoad m (g.addr + 16) 64 = g.group.setWidth 64 :=
    fm ⟨g.addr + 16, 8, g.group⟩ (by simp [HeapState.metaFieldsOf])
  have hav : Readable m (g.addr + 24) 4 ∧
      memLoad m (g.addr + 24) 32 = (g.avail.setWidth 64).setWidth 32 :=
    fm ⟨g.addr + 0x18, 4, g.avail.setWidth 64⟩ (by simp [HeapState.metaFieldsOf])
  have hfr : Readable m (g.addr + 28) 4 ∧
      memLoad m (g.addr + 28) 32 = (g.freed.setWidth 64).setWidth 32 :=
    fm ⟨g.addr + 0x1c, 4, g.freed.setWidth 64⟩ (by simp [HeapState.metaFieldsOf])
  have hw64 : Readable m (g.addr + 32) 8 ∧ memLoad m (g.addr + 32) 64 = g.word.setWidth 64 :=
    fm ⟨g.addr + 0x20, 8, g.word⟩ (by simp [HeapState.metaFieldsOf])
  have hw16 : Readable m (g.addr + 32) 2 ∧ memLoad m (g.addr + 32) 16 = g.word.setWidth 16 :=
    fm ⟨g.addr + 0x20, 2, g.word⟩ (by simp [HeapState.metaFieldsOf])
  have hw8 : Readable m (g.addr + 32) 1 ∧ memLoad m (g.addr + 32) 8 = g.word.setWidth 8 :=
    fm ⟨g.addr + 0x20, 1, g.word⟩ (by simp [HeapState.metaFieldsOf])
  have har : Readable m A 8 ∧ memLoad m A 64 = H.ctx.secret.setWidth 64 :=
    F _ (HeapState.mem_fields_area (H := H) hA)
  have hsec : Readable m (ctxAddr + BitVec.ofNat 64 0x0) 8 ∧
      memLoad m (ctxAddr + BitVec.ofNat 64 0x0) 64 = H.ctx.secret.setWidth 64 :=
    F _ (HeapState.mem_fields_secret (H := H))
  have e0 : ctxAddr + BitVec.ofNat 64 0x0 = ctxAddr := by decide
  rw [e0] at hsec
  refine
    { aligned := ?_
      hdr4 := ⟨h4.1, h4.2.trans (by decide)⟩
      hdr3 := ⟨h3.1, h3.2.trans (setWidth_hdr _)⟩
      hdr2 := ⟨h2.1, h2.2.trans (setWidth_off geom.offsetLt)⟩
      idxEq := geom.hdrIdx
      offsetLt := geom.offsetLt
      base := geom.ptrEq
      backPtr := ⟨hb.1, hb.2.trans (BitVec.setWidth_eq _)⟩
      memPtr := ⟨hmp.1, hmp.2.trans (BitVec.setWidth_eq _)⟩
      availF := ⟨hav.1, hav.2.trans (setWidth_32 _)⟩
      freedF := ⟨hfr.1, hfr.2.trans (setWidth_32 _)⟩
      word64 := ⟨hw64.1, hw64.2.trans (BitVec.setWidth_eq _)⟩
      word16 := hw16.2
      word8 := hw8.2
      area := by rw [harea]; exact ⟨har.1, har.2.trans (BitVec.setWidth_eq _)⟩
      ctxSecret := ⟨hsec.1, hsec.2.trans (BitVec.setWidth_eq _)⟩
      classes := fun i hi => by
        have hc : Readable m (sizeClassesAddr + BitVec.ofNat 64 (2 * i)) 2 ∧
            memLoad m (sizeClassesAddr + BitVec.ofNat 64 (2 * i)) 16 =
              (BitVec.ofNat 64 (sizeClass i)).setWidth 16 :=
          F _ (HeapState.mem_fields_class (H := H) hi)
        exact ⟨hc.1, hc.2.trans setWidth_class⟩
      idxLe := geom.idxLe
      availClear := geom.availClear
      freedClear := geom.freedClear
      scOk := hsc
      classRange := geom.classRange
      inMap := geom.inMap }
  rw [geom.ptrEq, Meta.storage]
  have hG := g.group.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, show (16 : BitVec 64).toNat = 16 from rfl,
    BitVec.toNat_ofNat]
  omega

end ProvableZdr.Mallocng
