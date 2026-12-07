import ProvableZdr.Mallocng.NtfRun

/-!
# `nontrivial_free`: the nested `free_group`

A nested group `g` (no mapping of its own) lives in slot `s` of an enclosing group `p` of a larger
class. Its release calls `get_meta(g->mem)`, clears `g->mem->meta`, and recurses into
`nontrivial_free(p, s.idx)` before freeing `g`'s meta. This file gives the pieces: `get_meta`'s
view of `s` in a laid-out heap, the callee's precondition, and the composed run.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

variable {E : HeapEnv}

/-- **Where a field lies**: in the static tables, in the context, or in a heap region. -/
theorem HeapLayout.field_zone {H : HeapState} (hl : HeapLayout E H) {f : Field} (hf : f ∈ H.fields) :
    f ∈ rodataFields ++ globalFields ∨ Within f.range (ctxAddr, ctxSize) ∨
      ∃ r ∈ H.regions, Within f.range r.range := by
  rcases HeapState.fields_cases hf with h | h
  · exact Or.inr (Or.inl (ctxField_within h))
  · rw [HeapState.fieldsWithout_nil] at h
    simp only [List.mem_append] at h
    rcases h with ((((((hs | hs) | har) | hme) | hfr) | hgz) | hsl) | ht
    · exact Or.inl (List.mem_append_left _ hs)
    · exact Or.inl (List.mem_append_right _ hs)
    · unfold HeapState.areaFields at har
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 har
      obtain ⟨prov, hreg⟩ := hl.areaRegion A hA
      have hw : Within (Field.range ⟨A, 8, H.ctx.secret⟩) (Region.range ⟨A, 4096, prov, .metaArea⟩) := by
        simp only [Within, Region.range, Field.range]; omega
      exact Or.inr (Or.inr ⟨_, hreg, hw⟩)
    · unfold HeapState.metaFields at hme
      obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
      have hx' : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
        List.mem_append_left _ (List.mem_map_of_mem hx)
      obtain ⟨r, hr, -, hw, -⟩ := hl.struct_within hx'
      exact Or.inr (Or.inr ⟨r, hr, Within.trans (metaField_within (hl.struct_low hx') hfx) hw⟩)
    · unfold HeapState.freeMetaFields at hfr
      obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
      have hx' : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
        List.mem_append_right _ (List.mem_map_of_mem hx)
      obtain ⟨r, hr, -, hw, -⟩ := hl.struct_within hx'
      exact Or.inr (Or.inr ⟨r, hr, Within.trans (freeField_within (hl.struct_low hx') hfx) hw⟩)
    all_goals
      have hz : f ∈ H.groupZoneFields := by
        unfold HeapState.groupZoneFields; simp only [List.mem_append]
        first
        | exact Or.inl (Or.inl hgz)
        | exact Or.inl (Or.inr hsl)
        | exact Or.inr ht
      obtain ⟨r, hr, -, h1, h2⟩ := hl.groupZone f hz
      exact Or.inr (Or.inr ⟨r, hr, h1, h2⟩)

/-- A range apart from the static fields, the context and every region is apart from every
field. -/
theorem HeapLayout.apart_fields {H : HeapState} (hl : HeapLayout E H) {w : Range}
    (hs : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w)
    (hc : NumDisjoint (ctxAddr, ctxSize) w) (hr : ∀ r ∈ H.regions, NumDisjoint r.range w) :
    ∀ f ∈ H.fields, NumDisjoint f.range w := fun f hf => by
  rcases hl.field_zone hf with h | h | ⟨r, hrr, h⟩
  · exact hs f h
  · exact NumDisjoint.within h ⟨Nat.le_refl _, Nat.le_refl _⟩ hc
  · exact NumDisjoint.within h ⟨Nat.le_refl _, Nat.le_refl _⟩ (hr r hrr)

/-- **`get_meta`'s view of an occupied slot**, from the layout and the memory of any heap that
holds the slot and its meta (`HeapInv.slotView` with the geometry given). -/
theorem slotView_of {Y : HeapState} {m : KernelData} (hl : HeapLayout E Y) (hmem : HeapMem E m Y)
    {g : Meta} (hg : g ∈ Y.metas) {s : Slot} (hs : s ∈ Y.slots) (geom : SlotGeom g s)
    (hsc : g.sc < 48 ∨ g.sc = 63) (halign : g.group.toNat % 16 = 0) :
    SlotView m Y.ctx.secret g s.ptr s.idx s.offset s.hdr := by
  have F := hmem.fields
  have fm : ∀ f ∈ HeapState.metaFieldsOf g, f.Holds m := fun f hf => F f (HeapState.mem_fields_meta hg hf)
  have fg : ∀ f ∈ HeapState.groupFieldsOf g, f.Holds m :=
    fun f hf => F f (HeapState.mem_fields_group hg hf)
  have fs : ∀ f ∈ HeapState.slotFieldsOf s, f.Holds m :=
    fun f hf => F f (HeapState.mem_fields_slot hs hf)
  obtain ⟨A, hA, k, hk, hgaddr, -⟩ :=
    hl.issued g.addr (List.mem_append_left _ (List.mem_map_of_mem hg))
  have hAal := hl.areaAligned A hA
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
  have har : Readable m A 8 ∧ memLoad m A 64 = Y.ctx.secret.setWidth 64 :=
    F _ (HeapState.mem_fields_area (H := Y) hA)
  have hsec : Readable m (ctxAddr + BitVec.ofNat 64 0x0) 8 ∧
      memLoad m (ctxAddr + BitVec.ofNat 64 0x0) 64 = Y.ctx.secret.setWidth 64 :=
    F _ (HeapState.mem_fields_secret (H := Y))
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
          F _ (HeapState.mem_fields_class (H := Y) hi)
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

/-- **The enclosing slot and group of a nested group**, and the enclosing meta after the
release's first stage: the same shape and masks (it is on another ring than `g`'s). -/
theorem enclosing {H : HeapState} (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
    (hmap : g.maplen = 0) :
    ∃ s ∈ H.slots, s.occ = .group g.addr ∧ s.ptr = g.group ∧ ∃ p0 ∈ H.metas, p0.addr = s.owner ∧
      g.sc < p0.sc ∧ SlotGeom p0 s ∧ ∃ p ∈ (dropMeta (unring H g) g).metas, SameShape p0 p ∧
        p.avail = p0.avail ∧ p.freed = p0.freed := by
  have hl := hwf.layout
  obtain ⟨-, -, hnest⟩ := hwf.groupOk g hg
  obtain ⟨s, hs, hocc, hptr, p0, hp0, hpo, hlt, -⟩ := hnest hmap
  obtain ⟨g1, hg1, hg1a, geom⟩ := hwf.slotOk s hs
  have e1 : g1 = p0 := hl.meta_unique hp0 hg1 (hg1a.trans hpo.symm)
  subst e1
  have hne : g1.addr ≠ g.addr := by
    intro h; have := hl.meta_unique hg hg1 h; subst this; omega
  obtain ⟨p, hpX, hr⟩ := mem_of_rel hwf hg hg1 hne
  refine ⟨s, hs, hocc, hptr, g1, hg1, hpo, hlt, geom, p, hpX, hr.shape, ?_⟩
  rcases hr.masks with h | ⟨hhd, -, -, -⟩
  · exact h
  · exfalso
    have hz : g1.addr ≠ 0 := hl.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hg1))
    have hin : g1.addr ∈ H.rings g.sc := by
      cases hL : (H.rings g.sc).erase g.addr with
      | nil => rw [hL] at hhd; exact absurd hhd hz
      | cons a t =>
        rw [hL] at hhd
        have : a ∈ (H.rings g.sc).erase g.addr := by rw [hL]; exact List.mem_cons_self
        rw [show g1.addr = a from hhd]; exact (List.mem_of_mem_erase this)
    obtain ⟨-, x, hx, hxa, hxs⟩ := hwf.ringClass g.sc g1.addr hin
    have := hl.meta_unique hg1 hx hxa
    subst this; omega

namespace Ntf

theorem ret63_low : ret63.toNat < Memory.userLimit := by decide +kernel

theorem ret64_low : ret64.toNat < Memory.userLimit := by decide +kernel

theorem enter64 (v : Regs) (m : KernelData) :
    Thread.enter image "nontrivial_free" 64 v m [] = some (atBlock 64 Fn.nontrivial_free.b64 v m) := by
  simp only [Thread.enter_of_func func_nontrivial_free, Fn.nontrivial_free.ir, Table.reduceGet?,
    Option.map_some]

theorem enter65 (v : Regs) (m : KernelData) :
    Thread.enter image "nontrivial_free" 65 v m [] = some (atBlock 65 Fn.nontrivial_free.b65 v m) := by
  simp only [Thread.enter_of_func func_nontrivial_free, Fn.nontrivial_free.ir, Table.reduceGet?,
    Option.map_some]

theorem NKeep.of_saved {v w : Regs} (h : CalleeSavedKept v w) : NKeep v w := h.2

theorem hdr_idx32 (h : BitVec 8) {i : Nat} (hi : h.toNat % 32 = i) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 h &&& 31)).setWidth 32 = BitVec.ofNat 32 i := by
  rw [setWidth_32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (31 : BitVec 32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := h.isLt; omega

/-- The static fields are fields of every heap. -/
theorem static_mem_fields {H : HeapState} {f : Field} (hf : f ∈ rodataFields ++ globalFields) :
    f ∈ H.fields := by
  unfold HeapState.fields; simp only [List.mem_append] at hf ⊢
  rcases hf with h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))

/-- A group's back-pointer lies in a group region of a laid-out heap. -/
theorem group_region {H : HeapState} (hl : HeapLayout E H) {y : Meta} (hy : y ∈ H.metas) :
    ∃ r ∈ H.regions, (∃ o, r.kind = .group o) ∧ Within (y.group, 8) r.range ∧
      r.base.toNat + r.len ≤ Memory.userLimit := by
  have hgf : (⟨y.group, 8, y.addr⟩ : Field) ∈ H.groupZoneFields := by
    unfold HeapState.groupZoneFields HeapState.groupFields
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨y, hy, by
      simp [HeapState.groupFieldsOf]⟩))
  obtain ⟨r, hr, hk, h1, h2⟩ := hl.groupZone _ hgf
  exact ⟨r, hr, hk, ⟨h1, h2⟩, hl.regionsLow r hr⟩

/-- Every footprint range is below the user limit. -/
theorem foot_low {H : HeapState} (hl : HeapLayout E H) :
    ∀ r ∈ H.footprint, r.1.toNat + r.2 ≤ Memory.userLimit := by
  intro r hr
  unfold HeapState.footprint at hr
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with (rfl | ⟨a, ha, rfl⟩) | ⟨y, hy, rfl⟩
  · simp only [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega
  · exact hl.struct_low (List.mem_append.2 ha)
  · obtain ⟨r, -, -, hw, hlow⟩ := group_region hl hy
    simp only [Within, Region.range] at hw ⊢; omega

/-- What `NtfKeeps` keeps of the footprint. -/
theorem foot_keeps {H H' : HeapState} (hk : NtfKeeps H H') :
    ∀ r ∈ H'.footprint, r ∈ H.footprint := by
  intro r hr
  unfold HeapState.footprint at hr ⊢
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hr ⊢
  rcases hr with (rfl | ⟨a, ha, rfl⟩) | ⟨y, hy, rfl⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨a, List.mem_append.1 (hk.addrs a (List.mem_append.2 ha)), rfl⟩)
  · obtain ⟨x, hx, hxy⟩ := hk.metas y hy
    exact Or.inr ⟨x, hx, by rw [hxy.group]⟩

/-- The free ring's head links back to its tail. -/
def FreeHeadOk (H : HeapState) : Prop :=
  ∀ f0 fs, H.frees = f0 :: fs → f0.prev = H.freeAddrs.getLastD 0

theorem getLastD_snoc {α : Type} (l : List α) (a d : α) : (l ++ [a]).getLastD d = a := by
  rw [List.getLastD_eq_getLast?, List.getLast?_append]; simp

theorem getLastD_cons_snoc {α : Type} (x : α) (l : List α) (a d : α) :
    (x :: (l ++ [a])).getLastD d = a := by
  rw [← List.cons_append, getLastD_snoc]

theorem freeHeadOk_freeQueue (H : HeapState) (a : BitVec 64) : FreeHeadOk (freeQueue H a) := by
  intro f0 fs hfr
  unfold freeQueue at hfr ⊢
  cases hH : H.frees with
  | nil =>
    simp only [hH, List.cons.injEq] at hfr ⊢
    rw [← hfr.1]; simp [HeapState.freeAddrs]
  | cons f fs' =>
    simp only [hH, List.map_cons, List.cons_append, List.cons.injEq, ↓reduceIte] at hfr ⊢
    rw [← hfr.1]
    simp only [HeapState.freeAddrs, List.map_cons, List.map_append, List.map_nil,
      getLastD_cons_snoc]

theorem NtfRel.freeHeadOk {H : HeapState} {g : Meta} {idx : Nat} {H' : HeapState}
    {mi : BitVec 64 × BitVec 64} (h0 : FreeHeadOk H) (h : NtfRel H g idx H' mi) : FreeHeadOk H' := by
  induction h with
  | orOnly => exact h0
  | requeue => unfold queueState; exact h0
  | releaseMapped => exact freeHeadOk_freeQueue _ _
  | releaseNested => exact freeHeadOk_freeQueue _ _

theorem freeHeadOk_release {H : HeapState} (hwf : HeapWF E H) (g : Meta) :
    FreeHeadOk (dropMeta (unring H g) g) := by
  intro f0 fs hfr
  have he : (dropMeta (unring H g) g).frees = H.frees := (unring_parts H g).2.2.1
  have hfa : (dropMeta (unring H g) g).freeAddrs = H.freeAddrs := by
    unfold HeapState.freeAddrs; rw [he]
  rw [hfa]; rw [he] at hfr
  exact hwf.free_head_prev hfr

/-- `nontrivial_free` restricted to the classes with `64 - sc < n`: the induction's
hypothesis. -/
def ntfSpecLt (n : Nat) : FnSpec KernelData where
  Ctx := NtfCtx
  pre c args m := NtfPre c args m ∧ 64 - c.g.sc < n
  post := ntfSpec.post

/-- The step bound of `nontrivial_free` at depth `64 - sc`. -/
def ntfBound (k : Nat) : Nat := 1000 * (k + 1)

theorem nest_arith (B : Nat) : 4 + (120 + (10 + (B + 1) + (8 + 24))) ≤ 200 + B := by omega

theorem add_arith (a b B : Nat) : a + (b + B) ≤ (a + b) + B := by omega

theorem group_in_foot {H : HeapState} {y : Meta} (hy : y ∈ H.metas) : (y.group, 8) ∈ H.footprint := by
  unfold HeapState.footprint
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩))

section Mid

variable {c : NtfCtx} (hp : NtfPre c c.call.args c.call.mem) (he : Entry c c.call.args c.call.mem)
include hp he

theorem stack_low : c.stack.1.toNat + c.stack.2 ≤ Memory.userLimit := by
  have hs := he.stk
  have := hp.stackHigh; have := hp.stackLow
  unfold NtfCtx.stack at hs ⊢; simp only at hs ⊢; omega

theorem stack_apart_fieldsOf {Y : HeapState} (hl : HeapLayout c.E Y) (hreg : Y.regions = c.H.regions)
    {w : Range} (hw : Within w c.stack) : ∀ f ∈ Y.fields, NumDisjoint f.range w :=
  hl.apart_fields
    (fun f hf => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw
      (hp.stackFields f (static_mem_fields hf)))
    (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw hp.stackCtx.symm)
    (fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw
      (hp.stackRegions r (hreg ▸ hr)))

theorem stack_apart_foot {w : Range} (hw : Within w c.stack) :
    ∀ r ∈ c.H.footprint, NumDisjoint r w := by
  intro r hr
  unfold HeapState.footprint at hr
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with (rfl | ⟨a, ha, rfl⟩) | ⟨y, hy, rfl⟩
  · exact stack_ctx hp hw
  · exact stack_struct hp hw (List.mem_append.2 ha)
  · obtain ⟨r, hr, -, hwr, -⟩ := group_region he.wf.layout hy
    exact NumDisjoint.within hwr hw (hp.stackRegions r hr)

/-- **A store into the stack scratch** keeps `MidMem`. -/
theorem MidMem.stackStore {X : HeapState} {mm : KernelData} (hm : MidMem c X mm)
    (hreg : X.regions = c.H.regions) {x : BitVec 64} {n : Nat} (val : BitVec n)
    (hx : Within (x, n / 8) c.stack) (hapart : NumDisjoint (x, n / 8) (c.call.rsp - 8, 16)) :
    MidMem c X (memStore mm x val) := by
  have hsl := stack_low hp he
  refine hm.store hp he hm.lay val
    (hm.mem.frame hm.inj (KeptBytes.store mm x val) fun w hw => ?_)
    List.mem_cons_self hx hsl hapart
  rw [List.mem_singleton] at hw; subst hw
  exact ⟨by unfold Within at hx; simp only at hx ⊢; omega, stack_apart_fieldsOf hp he hm.lay hreg hx⟩

set_option maxHeartbeats 400000 in
/-- **The nested `free_group`** (blocks 45, 63, `get_meta`, 64, the recursive call, 65, then
`free_meta`): `g`'s slot `s` in the enclosing group `p` is freed by the recursive call, which
`rec` covers (a larger class), then `g`'s meta is freed. -/
theorem nested_tail (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hmap : c.g.maplen = 0) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (200 + ntfBound (64 - c.g.sc - 1))
      (atBlock 45 Fn.nontrivial_free.b45 v mm) o ∧ ntfSpec.post c o := by
  have hwf := hp.inv.1
  have hl := hwf.layout
  -- the enclosing slot and meta
  obtain ⟨s, hs, hocc, hptr, p0, hp0, hpo, hlt, geom, pY, hpX, hsh, hav, hfr⟩ :=
    enclosing hwf hp.hg hmap
  have hpY : pY ∈ (unring c.H c.g).metas := (List.mem_filter.1 hpX).1
  have hsY : s ∈ (unring c.H c.g).slots := by rw [(unring_parts c.H c.g).2.2.2.2]; exact hs
  have geomY : SlotGeom pY s := SlotGeom.congr hsh (by rw [hav]; exact geom.availClear)
    (by rw [hfr]; exact geom.freedClear) geom
  have hscY : pY.sc = p0.sc := by unfold Meta.sc; rw [hsh.word]
  have hYreg : (unring c.H c.g).regions = c.H.regions := (unring_parts c.H c.g).2.2.2.1
  have hlX : HeapLayout c.E (dropMeta (unring c.H c.g) c.g) := (hl.unringed c.g).dropped c.g
  have hXreg : (dropMeta (unring c.H c.g) c.g).regions = c.H.regions := hYreg
  have kX : NtfKeeps c.H (dropMeta (unring c.H c.g) c.g) :=
    (NtfKeeps.unring c.H c.g).trans (NtfKeeps.dropMeta _ c.g)
  -- stack arithmetic
  have hge := rsp_ge hp he
  have hlen := he.len
  have hlow := hp.stackLow
  have hhigh := hp.stackHigh
  have e8 := he.rsp8
  have hsp : (c.call.rsp - 24).toNat = c.call.rsp.toNat - 24 :=
    rsp_sub_toNat (a := c.call.rsp) (k := 24) (by omega)
  have esp8 : c.call.rsp - 24 - 8 = c.call.rsp - BitVec.ofNat 64 32 := by bv_omega
  have hsp8 : (c.call.rsp - 24 - 8).toNat = c.call.rsp.toNat - 32 := by
    rw [esp8]; exact rsp_sub_toNat (by omega)
  have hsl := stack_low hp he
  have wsp : Within (c.call.rsp - 24, 16) c.stack :=
    stack_within hp he (by rw [hsp]; omega) (by rw [hsp]; omega)
  have wsp8 : Within (c.call.rsp - 24 - 8, 8) c.stack :=
    stack_within hp he (by rw [hsp8]; omega) (by rw [hsp8]; omega)
  have apsp : NumDisjoint (c.call.rsp - 24, 16) (c.call.rsp - 8, 16) := by
    unfold NumDisjoint; simp only; rw [hsp, e8]; omega
  have apsp8 : NumDisjoint (c.call.rsp - 24 - 8, 8) (c.call.rsp - 8, 16) := by
    unfold NumDisjoint; simp only; rw [hsp8, e8]; omega
  have halign : (c.call.rsp - 24).toNat % 16 = 0 := by rw [hsp]; have := hp.rspAlign; omega
  have wrS : ∀ {x : Range}, Within x c.stack → Writable image.code c.call.mem x.1 x.2 :=
    fun hx => hp.codeOk ▸ hp.stackRW.2.sub hx.1 hx.2
  have rdS : ∀ {x : Range}, Within x c.stack → Readable c.call.mem x.1 x.2 :=
    fun hx => hp.stackRW.1.sub hx.1 hx.2
  -- block 45: no mapping
  obtain ⟨g', hg', hgs⟩ := g_unring hp he
  have F := MetaFacts.of_fields fun f hf => hm.mem.fields f (HeapState.mem_fields_meta hg' hf)
  have hw1 : Readable mm (c.g.addr + 32) 8 := hgs.addr ▸ F.word.1
  have hw2 : memLoad mm (c.g.addr + 32) 64 = c.g.word := hgs.word ▸ hgs.addr ▸ F.word.2
  obtain ⟨v1, s45, k45, e0, -, e2, e3, e4, -, -, -, -, -, e23⟩ := b45_step v mm h3 hw1 hw2
  rw [ite_eq_left (show c.g.word.toNat / 4096 = 0 from hmap)] at s45
  -- block 63: spill, call `get_meta(g->mem)`
  obtain ⟨A, s63, hA4, hA7, hA9, hA3, k63⟩ := b63_call v1 mm (ga := c.g.addr)
    (sp := c.call.rsp - 24) (gp := c.g.group) (by rw [e3]; exact h3) (by rw [e4]; exact h4)
    (hgs.addr ▸ F.group.1) (hgs.group ▸ hgs.addr ▸ F.group.2) (hm.kept.writable (wrS wsp))
    halign ((writable_memStore_iff _).2 (hm.kept.writable (wrS wsp8)))
  have hm63a := hm.stackStore hp he hYreg (Value.get 128 v1[23]) wsp apsp
  have hm63 := hm63a.stackStore hp he hYreg ret63 wsp8 apsp8
  have sv : SlotView (memStore (memStore mm (c.call.rsp - 24) (Value.get 128 v1[23]))
      (c.call.rsp - 24 - 8) ret63) (unring c.H c.g).ctx.secret pY s.ptr s.idx s.offset s.hdr :=
    slotView_of hm63.lay hm63.mem hpY hsY geomY
      (by rw [hscY]; exact (hwf.metaOk p0 hp0).2.1) (by rw [hsh.group]; exact (hwf.groupOk p0 hp0).1)
  have hret63 : memLoad (memStore (memStore mm (c.call.rsp - 24) (Value.get 128 v1[23]))
      (c.call.rsp - 24 - 8) ret63) (c.call.rsp - 24 - 8) 64 = ret63 :=
    memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      ((writable_memStore_iff _).2 (hm.kept.writable (wrS wsp8)))
  have hspill : memLoad (memStore (memStore mm (c.call.rsp - 24) (Value.get 128 v1[23]))
      (c.call.rsp - 24 - 8) ret63) (c.call.rsp - 24) 128 = Value.get 128 v1[23] := by
    rw [load_store_apart hm63a.inj rfl (by rw [hsp]; omega) (by rw [hsp8]; omega)
      (by unfold NumDisjoint; simp only; rw [hsp, hsp8]; omega)]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (hm.kept.writable (wrS wsp))
  generalize hv23 : Value.get 128 v1[23] = val23 at s63 hm63a hm63 sv hret63 hspill
  generalize hM : memStore (memStore mm (c.call.rsp - 24) val23) (c.call.rsp - 24 - 8) ret63 = mm63
    at s63 hm63 sv hret63 hspill
  let cg : GetMetaCtx := ⟨⟨A, mm63⟩, (unring c.H c.g).ctx.secret, pY, s.idx, s.offset, s.hdr⟩
  have hcgret : cg.call.ret = ret63 := by
    show memLoad _ (Value.get 64 A[4]) 64 = ret63; rw [hA4]; exact hret63
  have pre1 : getMetaSpec.pre cg A cg.call.mem := by
    refine ⟨⟨rfl, rfl⟩, ⟨?_, by rw [hcgret]; exact ret63_low⟩, ?_⟩
    · show Readable _ (Value.get 64 A[4]) 8; rw [hA4]; exact hm63.kept.readable (rdS wsp8)
    · show SlotView _ _ _ (Value.get 64 A[7]) _ _ _; rw [hA7, ← hptr]; exact sv
  obtain ⟨o1, post1, resume1⟩ := StepsLe.call get_meta_within func_nontrivial_free s63 pre1
  obtain ⟨⟨htag1, hsp1, hcs1⟩, hst1, hv0, hv9, -, -⟩ := post1
  have accept1 : Frame.accepts (some ⟨64, ret63⟩) o1.tag = true := by
    rw [htag1]; exact Frame.accepts_self _ _ (by rw [hcgret])
  have r1 := resume1 _ accept1 (enter64 o1.values o1.store)
  have hst1' : o1.store = mm63 := hst1
  rw [hst1'] at r1
  have F63 := MetaFacts.of_fields fun f hf => hm63.mem.fields f (HeapState.mem_fields_meta hg' hf)
  -- block 64: clear `g->mem->meta`, call `nontrivial_free(p, idx)`
  have h3o : Value.get 64 o1.values[3] = c.g.addr := by
    show word o1.values 3 = _; rw [hcs1.1]; show Value.get 64 A[3] = _; rw [hA3, e3]; exact h3
  have h4o : Value.get 64 o1.values[4] = c.call.rsp - 24 := by
    show word o1.values 4 = _; rw [hsp1]; show Value.get 64 A[4] + 8 = _; rw [hA4, BitVec.sub_add_cancel]
  obtain ⟨rg, hrg, ⟨og, hko⟩, hwg, hrgl⟩ := group_region hl hp.hg
  have wG : Writable image.code mm63 c.g.group 8 := by
    have := (hm63.mem.rw rg (by rw [hYreg]; exact hrg) (by rw [hko]; rfl)).2
    rw [hp.codeOk] at this; exact this.sub hwg.1 hwg.2
  obtain ⟨A', s64, hA'4, hA'7, hA'6, hA'3, k64⟩ := b64_call o1.values _ (ga := c.g.addr)
    (sp := c.call.rsp - 24) (gp := c.g.group) (pa := pY.addr) (hb := s.hdr) h3o h4o
    (by rw [hv9]; exact hA9) hv0 (by rw [← hptr]; exact sv.hdr3.1) (by rw [← hptr]; exact sv.hdr3.2)
    (hgs.addr ▸ F63.group.1) (hgs.group ▸ hgs.addr ▸ F63.group.2) wG
    ((writable_memStore_iff _).2 (hm63.kept.writable (wrS wsp8)))
  -- the callee's precondition
  have hns := noSlots_of_hall hwf hp.hg hp.idxLe hp.availClear hp.freedClear hp.transit hall
  have hX1 := hm63.mem.dropped c.g
  have hX2 := HeapMem.headerStore hwf hp.hg hX1 hm63.inj (0 : BitVec 64)
  have kS := (KeptBytes.store mm63 c.g.group (0 : BitVec 64)).trans
    (KeptBytes.store _ (c.call.rsp - 24 - 8) ret64)
  have hinj64 := hm63.inj.of_space kS.space
  have hinjG := hm63.inj.of_space (KeptBytes.store mm63 c.g.group (0 : BitVec 64)).space
  have hX3 := hX2.frame hinjG (KeptBytes.store _ (c.call.rsp - 24 - 8) ret64) fun w hw => by
    rw [List.mem_singleton] at hw; subst hw
    exact ⟨by unfold Within at wsp8; simp only at wsp8 ⊢; omega,
      stack_apart_fieldsOf hp he hlX hXreg wsp8⟩
  have hret64 : memLoad (memStore (memStore mm63 c.g.group (0 : BitVec 64))
      (c.call.rsp - 24 - 8) ret64) (c.call.rsp - 24 - 8) 64 = ret64 :=
    memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      ((writable_memStore_iff _).2 (hm63.kept.writable (wrS wsp8)))
  have hgsc : c.g.sc < 64 := by rcases (hwf.metaOk c.g hp.hg).2.1 with h | h <;> omega
  have hlen' : 32 * (64 - pY.sc) + 64 + 32 ≤ c.stackLen := by
    simp only [NtfCtx.stackLen, ntfScratch, hmap, ite_true, hscY]; omega
  let c' : NtfCtx := ⟨⟨A', memStore (memStore mm63 c.g.group (0 : BitVec 64))
      (c.call.rsp - 24 - 8) ret64⟩, c.E, dropMeta (unring c.H c.g) c.g, pY, s.idx⟩
  have hA'4w : word A' 4 = c.call.rsp - 24 - 8 := hA'4
  have hrsp' : c'.call.rsp = c.call.rsp - 24 - 8 := hA'4
  have cap : c'.stackLen ≤ 32 * (64 - pY.sc) + 64 := (ntfScratch_bounds pY).2
  have hst' : (c'.call.rsp - BitVec.ofNat 64 c'.stackLen).toNat =
      c.call.rsp.toNat - 32 - c'.stackLen := by
    rw [hrsp', rsp_sub_toNat (by rw [hsp8]; omega), hsp8]
  have wst' : Within c'.stack c.stack := by
    have hs0 : (c.call.rsp - BitVec.ofNat 64 c.stackLen).toNat = c.call.rsp.toNat - c.stackLen :=
      he.stk
    show (c.call.rsp - BitVec.ofNat 64 c.stackLen).toNat ≤
        (c'.call.rsp - BitVec.ofNat 64 c'.stackLen).toNat ∧
      (c'.call.rsp - BitVec.ofNat 64 c'.stackLen).toNat + (c'.stackLen + 8) ≤
        (c.call.rsp - BitVec.ofNat 64 c.stackLen).toNat + (c.stackLen + 8)
    rw [hst', hs0]; omega
  have wrE : ∀ {x : Range}, Within x c.stack → Writable c.E.code c.call.mem x.1 x.2 :=
    fun hx => hp.stackRW.2.sub hx.1 hx.2
  have pre' : (ntfSpecLt (64 - c.g.sc)).pre c' A' c'.call.mem := by
    refine show NtfPre c' A' c'.call.mem ∧ 64 - pY.sc < 64 - c.g.sc from ⟨?_, ?_⟩
    · exact
      { holds := ⟨rfl, rfl⟩
        inj := hinj64
        inv := ⟨HeapWF.release hwf hp.hg hns, hX3⟩
        hg := hpX
        rdi := hA'7
        rsi := by
          show (word A' 6).setWidth 32 = _
          rw [show word A' 6 = _ from hA'6]; exact hdr_idx32 s.hdr geom.hdrIdx
        idxLe := geomY.idxLe
        availClear := geomY.availClear
        freedClear := geomY.freedClear
        transit := fun s' hs' ho hi => by
          have hs'H : s' ∈ c.H.slots := slots_release_sub hwf hp.hg hs'
          have hkey : (s'.owner, s'.idx) = (s.owner, s.idx) := by rw [ho, hi, hsh.addr, hpo]
          have := inj_of_nodup_map hwf.slotKeys hs'H hs hkey
          subst this
          have := (List.mem_filter.1 hs').2
          simp [hocc] at this
        stackLow := by rw [hrsp', hsp8]; omega
        stackHigh := by show (word A' 4).toNat + 8 ≤ _; rw [hA'4w, hsp8]; omega
        stackRW := ⟨kS.readable (hm63.kept.readable (rdS wst')),
          kS.writable (hm63.kept.writable (wrE wst'))⟩
        retOk := by
          show (memLoad (memStore (memStore mm63 c.g.group (0 : BitVec 64)) (c.call.rsp - 24 - 8)
            ret64) (word A' 4) 64).toNat < _
          rw [hA'4w, hret64]; exact ret64_low
        codeOk := hp.codeOk
        stackFields := stack_apart_fieldsOf hp he hlX hXreg wst'
        stackCtx := NumDisjoint.within wst' ⟨Nat.le_refl _, Nat.le_refl _⟩ hp.stackCtx
        stackRegions := fun r hr => by
          have hr' : r ∈ (dropMeta (unring c.H c.g) c.g).regions := hr
          rw [hXreg] at hr'
          exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ wst' (hp.stackRegions r hr')
        rspAlign := by
          show (word A' 4).toNat % 16 = 8; rw [hA'4w, hsp8]; have := hp.rspAlign; omega }
    · rw [hscY]; omega
  -- the recursive call
  obtain ⟨o2, post2, resume2⟩ := StepsLe.call rec func_nontrivial_free s64 pre'
  obtain ⟨⟨htag2, hsp2, hcs2⟩, H'', mi, hrec, hmem2, hmi1, hmi2, hk2⟩ := post2
  have hc'ret : c'.call.ret = ret64 := by
    show memLoad _ (word A' 4) 64 = ret64; rw [hA'4w]; exact hret64
  have accept2 : Frame.accepts (some ⟨64, ret64⟩) o2.tag = true := by
    rw [htag2]; exact Frame.accepts_self _ _ (by rw [hc'ret])
  have r2 := resume2 _ accept2 (enter65 o2.values o2.store)
  -- block 65: reload the spilled pair
  have h4o2 : word o2.values 4 = c.call.rsp - 24 := by
    rw [hsp2]; show word A' 4 + 8 = _; rw [hA'4w, BitVec.sub_add_cancel]
  have hA'3w : word A' 3 = word o1.values 3 := by unfold word; rw [hA'3]
  have hrd2 : Readable o2.store (c.call.rsp - 24) 16 :=
    hk2.readable (kS.readable (hm63.kept.readable (rdS wsp)))
  obtain ⟨v5, s65, k65, f0, f2, f3, f4, f23⟩ := b65_step o2.values o2.store h4o2 hrd2 halign
  -- the memory after the recursive call
  have kM := ((KeptBytes.store mm63 c.g.group (0 : BitVec 64)).trans
    (KeptBytes.store _ (c.call.rsp - 24 - 8) ret64)).trans hk2
  have kX2 : NtfKeeps c.H H'' := kX.trans hrec.keeps
  have hgfoot : (c.g.group, 8) ∈ c.H.footprint := group_in_foot hp.hg
  have hgl : c.g.group.toNat + 8 ≤ Memory.userLimit := foot_low hl _ hgfoot
  have hfootX : ∀ r ∈ (dropMeta (unring c.H c.g) c.g).footprint, r ∈ c.H.footprint := foot_keeps kX
  have hst'hi : c'.stack.1.toNat + c'.stack.2 = c.call.rsp.toNat - 24 := by
    show (c'.call.rsp - BitVec.ofNat 64 c'.stackLen).toNat + (c'.stackLen + 8) = _
    rw [hst']; omega
  -- a window of the stack at or above `rsp - 24` misses every write of block 64 and the callee
  have apartW : ∀ x : Range, Within x c.stack → c.call.rsp.toNat - 24 ≤ x.1.toNat →
      ∀ w ∈ [(c.g.group, 64 / 8)] ++ [(c.call.rsp - 24 - 8, 64 / 8)] ++
        (c'.stack :: (dropMeta (unring c.H c.g) c.g).footprint),
        w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint x w := by
    intro x hx hxl w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | hw
    · exact ⟨hgl, (stack_apart_foot hp he hx _ hgfoot).symm⟩
    · refine ⟨by simp only; rw [hsp8]; omega, ?_⟩
      unfold NumDisjoint; simp only; rw [hsp8]; omega
    · refine ⟨by show _ + _ ≤ _; rw [hst'hi]; omega, ?_⟩
      unfold NumDisjoint; exact Or.inr (by show _ + _ ≤ _; rw [hst'hi]; exact hxl)
    · exact ⟨foot_low hl _ (hfootX _ hw), (stack_apart_foot hp he hx _ (hfootX _ hw)).symm⟩
  have hinj2 : AllInjective o2.store := hm63.inj.of_space kM.space
  have wpush : Within (c.call.rsp - 8, 8) c.stack := (slots_within hp he).1
  have wret : Within (c.call.rsp, 8) c.stack := (slots_within hp he).2
  have hmid2 : MidMem c H'' o2.store := by
    refine ⟨NtfRel.layout hlX hrec, hmem2, hinj2, hm63.kept.absorb kM fun w hw => ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | rfl | hw
      · exact ⟨_, List.mem_cons_of_mem _ hgfoot, Nat.le_refl _, Nat.le_refl _, hgl⟩
      · exact ⟨_, List.mem_cons_self, wsp8.1, wsp8.2, hsl⟩
      · exact ⟨_, List.mem_cons_self, wst'.1, wst'.2, hsl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (hfootX _ hw), Nat.le_refl _, Nat.le_refl _,
          foot_low hl _ (hfootX _ hw)⟩
    · rw [kM.load_disj hm63.inj (by rw [e8]; omega) (apartW _ wpush (by rw [e8]; omega))]
      exact hm63.push
    · rw [kM.load_disj hm63.inj (by show c.call.rsp.toNat + 8 ≤ _; omega)
        (apartW _ wret (by show c.call.rsp.toNat - 24 ≤ c.call.rsp.toNat; omega))]
      exact hm63.ret
  have hspill2 : memLoad o2.store (c.call.rsp - 24) 128 = val23 := by
    rw [kM.load_disj hm63.inj (by show (c.call.rsp - 24).toNat + 16 ≤ _; rw [hsp]; omega)
      (apartW _ wsp (by show _ ≤ (c.call.rsp - 24).toNat; rw [hsp]; exact Nat.le_refl _))]
    exact hspill
  -- `free_meta(g)`
  have hgH : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  have hk5 : NKeep c.call.args v5 :=
    ((((((hk.trans k45).trans k63).trans (NKeep.of_saved hcs1)).trans k64).trans
      (NKeep.of_saved hcs2)).trans k65)
  have g3 : word v5 3 = c.g.addr := by
    unfold word; rw [f3]; show word o2.values 3 = _; rw [hcs2.1]; show word A' 3 = _
    rw [hA'3w]; exact h3o
  have g4 : word v5 4 = c.call.rsp - 24 := by unfold word; rw [f4]; exact h4o2
  have g23 := (show memLoad o2.store (c.call.rsp - 24) 128 = pairOf c.g.addr by
    rw [hspill2, ← hv23, e23]; exact h23)
  have hiss := issued_keeps kX2 (hl.issued c.g.addr hgH)
  have hnot : c.g.addr ∉ H''.metaAddrs ++ H''.freeAddrs :=
    fun hm' => notin_release hl hp.hg (hrec.keeps.addrs _ hm')
  have hlink : ∀ f0 fs, H''.frees = f0 :: fs → f0.prev = H''.freeAddrs.getLastD 0 :=
    NtfRel.freeHeadOk (freeHeadOk_release hwf c.g) hrec
  obtain ⟨o, x50, hret, hmemQ, ho0, ho2, hkept⟩ :=
    freeMeta_tail hp he hmid2 hk5 g3 g4 (f23.trans g23) hiss hnot kX2.addrs hlink
  -- the step count
  have hB : ntfBound (64 - pY.sc) ≤ ntfBound (64 - c.g.sc - 1) := by
    unfold ntfBound; rw [hscY]; omega
  have r1' : StepsLe image 120 _ _ := r1.mono (Nat.le_of_ble_eq_true rfl)
  have r2' : StepsLe image (10 + (ntfBound (64 - c.g.sc - 1) + 1)) _ _ :=
    r2.mono (Nat.add_le_add (Nat.le_of_ble_eq_true rfl) (Nat.add_le_add_right hB 1))
  have x45 : ExecWithin image (200 + ntfBound (64 - c.g.sc - 1))
      (atBlock 45 Fn.nontrivial_free.b45 v mm) o :=
    (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s45
      (r1'.exec (r2'.exec (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide)
        s65 x50)))).mono (by exact nest_arith _)
  have hw0 : word o.values 0 = mi.1 := by
    have : word o.values 0 = word o2.values 0 := by unfold word; rw [ho0, f0]
    rw [this]; exact hmi1
  have hw2 : word o.values 2 = mi.2 := by
    have : word o.values 2 = word o2.values 2 := by unfold word; rw [ho2, f2]
    rw [this]; exact hmi2
  have hrel : NtfRel c.H c.g c.idx (freeQueue H'' c.g.addr) mi :=
    NtfRel.releaseNested hp.hg hall hmap hs hocc hpX (hsh.addr.trans hpo) hrec
  refine ⟨o, x45, ?_⟩
  exact (⟨hret, freeQueue H'' c.g.addr, mi, hrel, hmemQ, hw0, hw2, hkept⟩ : c.call.Returns o ∧
    ∃ H' mi, NtfRel c.H c.g c.idx H' mi ∧ HeapMem c.E o.store H' ∧ word o.values 0 = mi.1 ∧
      word o.values 2 = mi.2 ∧ KeptBytes c.call.mem o.store (c.stack :: c.H.footprint))

/-- **`free_group`** from block 45, mapped or nested. -/
theorem from45 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (200 + ntfBound (64 - c.g.sc - 1))
      (atBlock 45 Fn.nontrivial_free.b45 v mm) o ∧ ntfSpec.post c o := by
  by_cases hmap : c.g.maplen = 0
  · exact nested_tail hp he hall hmap hm hk h3 h4 h23 rec
  · obtain ⟨o, x, hpost⟩ := mapped_tail hp he hall hmap hm hk h3 h4 h23 h0
    exact ⟨o, x.mono (by omega), hpost⟩

/-- **The usage update** (block 44, `ctx.usage_by_class[sc] -= cnt`), then `free_group`. -/
theorem from44 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) (h8 : Value.get 64 v[8] = ctxAddr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (210 + ntfBound (64 - c.g.sc - 1))
      (atBlock 44 Fn.nontrivial_free.b44 v mm) o ∧ ntfSpec.post c o := by
  have hlast : c.g.lastIdx < 32 := (hp.inv.1.metaOk c.g hp.hg).1
  obtain ⟨v1, s44, k44, e0, -, e3, e4, -, -, -, -, -, e23⟩ := b44_step v mm h8 h2 h10 hsc hlast
    (ctxScratch_writable hp he hm (by omega))
  have hm1 := hm.scratch hp he (off := 0x1d0 + 8 * c.g.sc) (by omega) (by omega)
    (memLoad mm (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * c.g.sc)) 64 -
      BitVec.ofNat 64 (c.g.lastIdx + 1))
  obtain ⟨o, x, hpost⟩ := from45 hp he hall hm1 (hk.trans k44) (by rw [e3]; exact h3)
    (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e0]; exact h0) rec
  exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 10) (by decide) (by decide) s44 x).mono
    (by exact add_arith 10 200 _), hpost⟩

end Mid

end Ntf

end ProvableZdr.Mallocng
