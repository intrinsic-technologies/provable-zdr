import ProvableZdr.Mallocng.Model
import ProvableZdr.Mallocng.View
import LinuxUserProofs.VM.UserMemory

/-!
# `HeapMem` across the heap's stores

- `HeapMem.frame`: a footprint apart from every field keeps `HeapMem` (the stack, unpinned
  context bytes).
- `HeapMem.orMeta`: `a_or(&g->freed_mask, self)` takes `HeapMem E m H` to
  `HeapMem E m' (H.updMetas (orMeta g idx))`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

/-- `a + c` for a small offset, written as a literal. -/
theorem toNat_add_lit {a : BitVec 64} {c : Nat} (hc : c < 64)
    (h : a.toNat + 64 ≤ Memory.userLimit) :
    (a + (BitVec.ofNat 64 c)).toNat = a.toNat + c :=
  toNat_add_small (by unfold Memory.userLimit at h; omega)

/-- The facts a meta's fields give, at the widths the code loads. -/
structure MetaFacts (m : KernelData) (g : Meta) : Prop where
  prev : Readable m g.addr 8 ∧ memLoad m g.addr 64 = g.prev
  next : Readable m (g.addr + 8) 8 ∧ memLoad m (g.addr + 8) 64 = g.next
  group : Readable m (g.addr + 16) 8 ∧ memLoad m (g.addr + 16) 64 = g.group
  avail : Readable m (g.addr + 24) 4 ∧ memLoad m (g.addr + 24) 32 = g.avail
  freed : Readable m (g.addr + 28) 4 ∧ memLoad m (g.addr + 28) 32 = g.freed
  word : Readable m (g.addr + 32) 8 ∧ memLoad m (g.addr + 32) 64 = g.word
  word16 : memLoad m (g.addr + 32) 16 = g.word.setWidth 16
  word8 : memLoad m (g.addr + 32) 8 = g.word.setWidth 8

theorem MetaFacts.of_fields {m : KernelData} {g : Meta}
    (h : ∀ f ∈ HeapState.metaFieldsOf g, f.Holds m) : MetaFacts m g := by
  have hp : Readable m g.addr 8 ∧ memLoad m g.addr 64 = g.prev.setWidth 64 :=
    h ⟨g.addr, 8, g.prev⟩ (by simp [HeapState.metaFieldsOf])
  have hn : Readable m (g.addr + 8) 8 ∧ memLoad m (g.addr + 8) 64 = g.next.setWidth 64 :=
    h ⟨g.addr + 8, 8, g.next⟩ (by simp [HeapState.metaFieldsOf])
  have hg : Readable m (g.addr + 16) 8 ∧ memLoad m (g.addr + 16) 64 = g.group.setWidth 64 :=
    h ⟨g.addr + 16, 8, g.group⟩ (by simp [HeapState.metaFieldsOf])
  have ha : Readable m (g.addr + 24) 4 ∧
      memLoad m (g.addr + 24) 32 = (g.avail.setWidth 64).setWidth 32 :=
    h ⟨g.addr + 0x18, 4, g.avail.setWidth 64⟩ (by simp [HeapState.metaFieldsOf])
  have hf : Readable m (g.addr + 28) 4 ∧
      memLoad m (g.addr + 28) 32 = (g.freed.setWidth 64).setWidth 32 :=
    h ⟨g.addr + 0x1c, 4, g.freed.setWidth 64⟩ (by simp [HeapState.metaFieldsOf])
  have hw : Readable m (g.addr + 32) 8 ∧ memLoad m (g.addr + 32) 64 = g.word.setWidth 64 :=
    h ⟨g.addr + 0x20, 8, g.word⟩ (by simp [HeapState.metaFieldsOf])
  have hw16 : Readable m (g.addr + 32) 2 ∧ memLoad m (g.addr + 32) 16 = g.word.setWidth 16 :=
    h ⟨g.addr + 0x20, 2, g.word⟩ (by simp [HeapState.metaFieldsOf])
  have hw8 : Readable m (g.addr + 32) 1 ∧ memLoad m (g.addr + 32) 8 = g.word.setWidth 8 :=
    h ⟨g.addr + 0x20, 1, g.word⟩ (by simp [HeapState.metaFieldsOf])
  exact ⟨⟨hp.1, hp.2.trans (BitVec.setWidth_eq _)⟩, ⟨hn.1, hn.2.trans (BitVec.setWidth_eq _)⟩,
    ⟨hg.1, hg.2.trans (BitVec.setWidth_eq _)⟩, ⟨ha.1, ha.2.trans (setWidth_32 _)⟩,
    ⟨hf.1, hf.2.trans (setWidth_32 _)⟩, ⟨hw.1, hw.2.trans (BitVec.setWidth_eq _)⟩, hw16.2, hw8.2⟩

/-! ## Wide stores and the context -/

theorem storedByte_toNat {n : Nat} (v : BitVec n) (i : Nat) :
    (storedByte v i).toNat = v.toNat >>> (8 * i) % 256 := by
  unfold storedByte; simp

theorem storedByte_slice (V : BitVec 128) (o i : Nat) (hi : i < 8) :
    storedByte V (o + i) = storedByte (V.extractLsb' (8 * o) 64) i := by
  apply UInt8.toNat_inj.mp
  rw [storedByte_toNat, storedByte_toNat, BitVec.extractLsb'_toNat]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and, show 8 * i + j < 64 by omega]
    congr 1; omega
  · simp [hj]

theorem punpck_lane0 (a : BitVec 64) :
    (punpcklSpec 64 (movdSpec 64 128 a) (movdSpec 64 128 a)).extractLsb' 0 64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', punpcklSpec, getLsbD_ofLanes _ _ (by omega)]
  simp [hk, lane, movdSpec, show k / 64 = 0 by omega, show k % 64 = k by omega, show k < 128 by omega]

theorem punpck_lane1 (a : BitVec 64) :
    (punpcklSpec 64 (movdSpec 64 128 a) (movdSpec 64 128 a)).extractLsb' 64 64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', punpcklSpec, getLsbD_ofLanes _ _ (by omega)]
  simp [hk, lane, movdSpec, show (64 + k) / 64 = 1 by omega, show (64 + k) % 64 = k by omega,
    show 64 + k < 128 by omega]
  intro _; omega

/-- A 64-bit load inside a 128-bit store reads that slice. -/
theorem load_store128 {code : CodeMap} {m : KernelData} {x : BitVec 64} (V : BitVec 128)
    (hw : Writable code m x 16) (o : Nat) (ho : o + 8 ≤ 16) :
    memLoad (memStore m x V) (x + BitVec.ofNat 64 o) 64 = V.extractLsb' (8 * o) 64 := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    LinuxUserProofs.VM.memByte_memStore_kernel code m x V (by decide) hw (o + i) (by omega)]
  exact storedByte_slice V o i (by omega)

/-- The address of `ctx.active[sc]`. -/
def activeAddr (sc : Nat) : BitVec 64 := ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)

theorem activeAddr_toNat {sc : Nat} (h : sc < 48) :
    (activeAddr sc).toNat = 0x417400 + 0x50 + 8 * sc := by
  unfold activeAddr; rw [toNat_add_small (by rw [ctxAddr_toNat]; omega), ctxAddr_toNat]; omega

theorem activeAddr_within {sc : Nat} (h : sc < 48) : Within (activeAddr sc, 8) (ctxAddr, ctxSize) := by
  simp only [Within]; rw [activeAddr_toNat h, ctxAddr_toNat]; unfold ctxSize; omega

/-- The context fields after replacing ring `sc` (`sc < 48`): unchanged and apart from
`active[sc]`, or the new `active[sc]`. -/
theorem mem_ctxFields_setRing' {H : HeapState} {sc : Nat} (hsc : sc < 48) {r : List (BitVec 64)}
    {f : Field} (hf : f ∈ (H.setRing sc r).ctxFields) :
    (f ∈ H.ctxFields ∧ NumDisjoint f.range (activeAddr sc, 8)) ∨
      f = HeapState.ctxField (0x50 + 8 * sc) 8 (r.headD 0) := by
  have key : ∀ off w (v : BitVec 64), off + w ≤ 0x3a0 →
      (off + w ≤ 0x50 + 8 * sc ∨ 0x58 + 8 * sc ≤ off) →
      NumDisjoint (HeapState.ctxField off w v).range (activeAddr sc, 8) := by
    intro off w v h1 h2
    simp only [NumDisjoint, HeapState.ctxField, Field.range]
    rw [toNat_add_small (by rw [ctxAddr_toNat]; omega), ctxAddr_toNat, activeAddr_toNat hsc]
    omega
  unfold HeapState.ctxFields at hf
  rw [List.mem_append, List.mem_append] at hf
  rcases hf with (h | h) | h
  · left
    refine ⟨by unfold HeapState.ctxFields; exact List.mem_append_left _ (List.mem_append_left _ h), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> subst h <;>
      exact key _ _ _ (by omega) (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at hi
    by_cases his : i = sc
    · subst his; right; simp [HeapState.active, HeapState.setRing]
    · left
      refine ⟨by
        unfold HeapState.ctxFields
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, by simp [HeapState.active, HeapState.setRing, his]⟩)), ?_⟩
      apply key _ _ _ (by omega)
      rcases Nat.lt_or_gt_of_ne his with h' | h' <;> omega
  · left
    rw [List.mem_singleton] at h; subst h
    exact ⟨by unfold HeapState.ctxFields; exact List.mem_append_right _ (List.mem_singleton_self _),
      key _ _ _ (by omega) (by omega)⟩

namespace HeapLayout

/-- Every field outside the context and the given structs is apart from the context. -/
theorem fieldsWithout_ctx (hwf : HeapLayout E H) {as : List (BitVec 64)} {f : Field}
    (hf : f ∈ H.fieldsWithout as) : NumDisjoint f.range (ctxAddr, ctxSize) := by
  have gz : ∀ {f : Field}, f ∈ H.groupZoneFields → NumDisjoint f.range (ctxAddr, ctxSize) := by
    intro f hz'
    obtain ⟨s, hs, -, h1, h2⟩ := hwf.groupZone f hz'
    exact NumDisjoint.within (show Within f.range s.range from ⟨h1, h2⟩)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regionsCtx s hs)
  unfold HeapState.fieldsWithout at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((hs | hs) | har) | hme) | hfr) | hg) | hsl) | ht
  · have e1 : sizeClassesAddr.toNat = 0x413920 := rfl
    have e2 : debruijnAddr.toNat = 0x4138c0 := rfl
    have e3 : medCntAddr.toNat = 0x4138e0 := rfl
    have e4 : smallCntAddr.toNat = 0x4138f0 := rfl
    unfold rodataFields at hs
    simp only [List.mem_append, List.mem_map, List.mem_range] at hs
    rcases hs with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · simp only [NumDisjoint, Field.range]
      rw [toNat_add_small (by rw [e1]; omega), e1, ctxAddr_toNat]; unfold ctxSize; omega
    · simp only [NumDisjoint, Field.range]
      rw [toNat_add_small (by rw [e2]; omega), e2, ctxAddr_toNat]; unfold ctxSize; omega
    · simp only [NumDisjoint, Field.range]
      rw [toNat_add_small (by rw [e3]; omega), e3, ctxAddr_toNat]; unfold ctxSize; omega
    · simp only [NumDisjoint, Field.range]
      rw [toNat_add_small (by rw [e4]; omega), e4, ctxAddr_toNat]; unfold ctxSize; omega
  · unfold globalFields at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have e1 : needLocksAddr.toNat = 0x417363 := rfl
    have e2 : mallocLockAddr.toNat = 0x4177a0 := rfl
    have e3 : mallocReplacedAddr.toNat = 0x4177a8 := rfl
    rcases hs with rfl | rfl | rfl <;> simp only [NumDisjoint, Field.range, e1, e2, e3,
      ctxAddr_toNat, ctxSize] <;> omega
  · unfold HeapState.areaFields at har
    obtain ⟨A', hA', rfl⟩ := List.mem_map.1 har
    obtain ⟨prov, hreg⟩ := hwf.areaRegion A' hA'
    exact NumDisjoint.within (show Within (A', 8) (A', 4096) by simp only [Within]; omega)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regionsCtx _ hreg)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    exact NumDisjoint.within (metaField_within (hwf.struct_low hxa) hfx)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.struct_ctx hxa)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    exact NumDisjoint.within (freeField_within (hwf.struct_low hxa) hfx)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.struct_ctx hxa)
  · exact gz (List.mem_append_left _ (List.mem_append_left _ hg))
  · exact gz (List.mem_append_left _ (List.mem_append_right _ hsl))
  · exact gz (List.mem_append_right _ ht)

end HeapLayout

/-- **Frame**: a footprint apart from every field keeps `HeapMem`. -/
theorem HeapMem.frame {m m' : KernelData} {W : List Range} (hmem : HeapMem E m H)
    (hinj : AllInjective m) (hk : KeptBytes m m' W)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧ ∀ f ∈ H.fields, NumDisjoint f.range w) :
    HeapMem E m' H :=
  ⟨fun f hf => (hmem.fields f hf).of_kept hinj hk fun w hw => ⟨(hW w hw).1, (hW w hw).2 f hf⟩,
    fun r hr hrw => ⟨hk.readable (hmem.rw r hr hrw).1, hk.writable (hmem.rw r hr hrw).2⟩,
    ⟨hk.readable hmem.ctxRW.1, hk.writable hmem.ctxRW.2⟩⟩

/-- A meta's struct is writable: it lies in a read-write meta area. -/
theorem HeapInv.struct_writable {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    {a : BitVec 64} (ha : a ∈ H.metaAddrs ++ H.freeAddrs) :
    Readable m a metaBytes ∧ Writable E.code m a metaBytes := by
  obtain ⟨r, hr, hk, ⟨h1, h2⟩, -⟩ := hwf.struct_within ha
  have hrw := hmem.rw r hr (by rw [hk]; rfl)
  exact ⟨hrw.1.sub h1 h2, hrw.2.sub h1 h2⟩

/-- **`a_or`**: storing `freed | self` into `g`'s `freed_mask` realises `H.updMetas (orMeta g idx)`. -/
theorem HeapMem.orMeta {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {g : Meta} (hg : g ∈ H.metas) (idx : Nat) :
    HeapMem E (memStore m (g.addr + 28) (g.freed ||| selfMask idx))
      (H.updMetas (orMeta g idx)) := by
  have hga : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  have hlow := hwf.struct_low hga
  obtain ⟨hrd, hwr⟩ := HeapInv.struct_writable hwf hmem hga
  have e28 : (g.addr + 28).toNat = g.addr.toNat + 28 := toNat_add_small (c := 28) (by unfold Memory.userLimit metaBytes at *; omega)
  have hw28 : Writable E.code m (g.addr + 28) 4 :=
    hwr.sub (by omega) (by rw [e28]; unfold metaBytes; omega)
  have hk := KeptBytes.store m (g.addr + 28) (g.freed ||| selfMask idx)
  have hW : ∀ w ∈ [((g.addr + 28), 32 / 8)], w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; rw [List.mem_singleton] at hw; subst hw; simp only; unfold metaBytes at hlow; omega
  have hF := hmem.fields
  refine ⟨fun f hf => ?_, fun r hr hrw => ?_, ?_⟩
  · rcases HeapState.mem_fields_updMetas (orMeta_shape g idx) (as := [g.addr])
      (fun x hx => by unfold ProvableZdr.Mallocng.orMeta; simp [show x.addr ≠ g.addr by simpa using hx])
      (hwf.meta_not_free hg) hf with h | h | ⟨x, hx, hxa, hfx⟩
    · exact (hF f (HeapState.fieldsWithout_sub h)).of_kept hinj hk fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        refine ⟨hW _ (List.mem_singleton_self _), ?_⟩
        have := hwf.fieldsWithout_apart (List.mem_singleton_self _) hga h
        exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
          (by simp only [Within]; rw [e28]; unfold metaBytes; omega) this
    · have hfH : f ∈ H.fields := by
        unfold HeapState.fields; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      exact (hF f hfH).of_kept hinj hk fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        refine ⟨hW _ (List.mem_singleton_self _), ?_⟩
        exact NumDisjoint.within (ctxField_within h)
          (by simp only [Within]; rw [e28]; unfold metaBytes; omega) (hwf.struct_ctx hga).symm
    · rw [List.mem_singleton] at hxa
      have hxg := hwf.meta_unique hg hx hxa
      subst hxg
      have hor : ProvableZdr.Mallocng.orMeta x idx x = { x with freed := x.freed ||| selfMask idx } := by
        unfold ProvableZdr.Mallocng.orMeta; simp
      rw [hor] at hfx
      simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hfx
      have e8 : (x.addr + 8).toNat = x.addr.toNat + 8 := toNat_add_small (c := 8) (by unfold Memory.userLimit metaBytes at *; omega)
      have e16 : (x.addr + 16).toNat = x.addr.toNat + 16 := toNat_add_small (c := 16) (by unfold Memory.userLimit metaBytes at *; omega)
      have e24 : (x.addr + 0x18).toNat = x.addr.toNat + 24 := toNat_add_small (c := 24) (by unfold Memory.userLimit metaBytes at *; omega)
      have e32 : (x.addr + 0x20).toNat = x.addr.toNat + 32 := toNat_add_small (c := 32) (by unfold Memory.userLimit metaBytes at *; omega)
      have keep : ∀ f', f' ∈ HeapState.metaFieldsOf x →
          NumDisjoint f'.range ((x.addr + 28), 4) → f'.Holds (memStore m (x.addr + 28)
            (x.freed ||| selfMask idx)) := fun f' hf' hd =>
        (hF f' (HeapState.mem_fields_meta hx hf')).of_kept hinj hk fun w hw => by
          rw [List.mem_singleton] at hw; subst hw; exact ⟨hW _ (List.mem_singleton_self _), hd⟩
      rcases hfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact keep _ (by simp [HeapState.metaFieldsOf])
          (by simp only [NumDisjoint, Field.range]; rw [e28]; omega)
      · exact keep _ (by simp [HeapState.metaFieldsOf])
          (by simp only [NumDisjoint, Field.range]; rw [e28, e8]; omega)
      · exact keep _ (by simp [HeapState.metaFieldsOf])
          (by simp only [NumDisjoint, Field.range]; rw [e28, e16]; omega)
      · exact keep _ (by simp [HeapState.metaFieldsOf])
          (by simp only [NumDisjoint, Field.range]; rw [e28, e24]; omega)
      · show Readable _ (x.addr + 28) 4 ∧ memLoad _ (x.addr + 28) 32 = _
        refine ⟨Readable.memStore (hrd.sub (b := x.addr + 28) (k := 4) (by omega)
          (by rw [e28]; unfold metaBytes; omega)) _ _, ?_⟩
        rw [memLoad_memStore_kernel E.code m (x.addr + 28) (by decide) (by decide) _ hw28]
        exact (setWidth_32 _).symm
      · exact keep _ (by simp [HeapState.metaFieldsOf])
          (by simp only [NumDisjoint, Field.range]; rw [e28, e32]; omega)
      · exact keep _ (by simp [HeapState.metaFieldsOf])
          (by simp only [NumDisjoint, Field.range]; rw [e28, e32]; omega)
      · exact keep _ (by simp [HeapState.metaFieldsOf])
          (by simp only [NumDisjoint, Field.range]; rw [e28, e32]; omega)
  · exact ⟨Readable.memStore (hmem.rw r hr hrw).1 _ _, Writable.memStore (hmem.rw r hr hrw).2 _ _⟩
  · exact ⟨Readable.memStore hmem.ctxRW.1 _ _, Writable.memStore hmem.ctxRW.2 _ _⟩

/-- The value `movq xmm0, rdi; punpcklqdq xmm0, xmm0` builds: `g` in both 64-bit lanes. -/
noncomputable def pairOf (a : BitVec 64) : BitVec 128 :=
  punpcklSpec 64 (movdSpec 64 128 a) (movdSpec 64 128 a)

theorem queueMeta_self (g : Meta) :
    queueMeta g g.addr g.addr g = { g with prev := g.addr, next := g.addr } := by
  unfold queueMeta; simp

theorem queueMeta_other (g : Meta) {hd tl : BitVec 64} {x : Meta} (hg : x.addr ≠ g.addr)
    (hh : x.addr ≠ hd) (ht : x.addr ≠ tl) : queueMeta g hd tl x = x := by
  unfold queueMeta; simp [hg, hh, ht]

/-- **`queue` into an empty ring** (`b66`): `g->prev = g->next = g` by one 16-byte store, then
`ctx.active[sc] = g`. -/
theorem HeapMem.queueEmpty {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {g : Meta} (hg : g ∈ H.metas) (hsc : g.sc < 48)
    (hr : H.rings g.sc = []) :
    HeapMem E (memStore (memStore m g.addr (pairOf g.addr)) (activeAddr g.sc) g.addr)
      (queueState H g) := by
  have hga : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  have hlow := hwf.struct_low hga
  obtain ⟨hrd, hwr⟩ := HeapInv.struct_writable hwf hmem hga
  have hw16 : Writable E.code m g.addr 16 := hwr.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  have hwA : Writable E.code (memStore m g.addr (pairOf g.addr)) (activeAddr g.sc) 8 :=
    Writable.memStore (hmem.ctxRW.2.sub (activeAddr_within hsc).1 (activeAddr_within hsc).2) _ _
  have hrA : Readable m (activeAddr g.sc) 8 :=
    hmem.ctxRW.1.sub (activeAddr_within hsc).1 (activeAddr_within hsc).2
  have hk1 := KeptBytes.store m g.addr (pairOf g.addr)
  have hk2 := KeptBytes.store (memStore m g.addr (pairOf g.addr)) (activeAddr g.sc) g.addr
  have hk := hk1.trans hk2
  have hinj1 : AllInjective (memStore m g.addr (pairOf g.addr)) := hinj.of_space hk1.space
  have hlowA : (activeAddr g.sc).toNat + 8 ≤ Memory.userLimit := by
    rw [activeAddr_toNat hsc]; unfold Memory.userLimit; omega
  have hW : ∀ w ∈ [(g.addr, 128 / 8)] ++ [(activeAddr g.sc, 64 / 8)],
      w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp only; unfold metaBytes at hlow; omega
    · exact hlowA
  -- the struct and the context word are apart
  have hsa : NumDisjoint (g.addr, 128 / 8) (activeAddr g.sc, 64 / 8) :=
    NumDisjoint.within (show Within (g.addr, 128 / 8) (g.addr, metaBytes) by
      simp only [Within]; unfold metaBytes; omega) (activeAddr_within hsc) (hwf.struct_ctx hga)
  have hQ : queueState H g = (H.setRing g.sc [g.addr]).updMetas (queueMeta g g.addr g.addr) := by
    unfold queueState; rw [hr]; rfl
  rw [hQ]
  have hF := hmem.fields
  have kept : ∀ f ∈ H.fields, NumDisjoint f.range (g.addr, 16) →
      NumDisjoint f.range (activeAddr g.sc, 8) →
      f.Holds (memStore (memStore m g.addr (pairOf g.addr)) (activeAddr g.sc) g.addr) :=
    fun f hf h1 h2 => (hF f hf).of_kept hinj hk fun w hw => by
      refine ⟨hW w hw, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact h1
      · exact h2
  refine ⟨fun f hf => ?_, fun r hr' hrw => ?_, ?_⟩
  · have hl1 : HeapLayout E (H.setRing g.sc [g.addr]) := hwf.setRing _ _
    have hg1 : g ∈ (H.setRing g.sc [g.addr]).metas := hg
    rcases HeapState.mem_fields_updMetas (queueMeta_shape g g.addr g.addr) (as := [g.addr])
      (fun x hx => queueMeta_other g (by simpa using hx) (by simpa using hx) (by simpa using hx))
      (hl1.meta_not_free hg1) hf with h | h | ⟨x, hx, hxa, hfx⟩
    · have h : f ∈ H.fieldsWithout [g.addr] := h
      exact kept f (HeapState.fieldsWithout_sub h)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
          (show Within (g.addr, 16) (g.addr, metaBytes) by simp only [Within]; unfold metaBytes; omega)
          (hwf.fieldsWithout_apart (List.mem_singleton_self _) hga h))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (activeAddr_within hsc)
          (hwf.fieldsWithout_ctx h))
    · rcases mem_ctxFields_setRing' hsc h with ⟨hc, hca⟩ | rfl
      · have hfH : f ∈ H.fields := by
          unfold HeapState.fields; simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
        exact kept f hfH (NumDisjoint.within (ctxField_within hc)
          (show Within (g.addr, 16) (g.addr, metaBytes) by simp only [Within]; unfold metaBytes; omega)
          (hwf.struct_ctx hga).symm) hca
      · refine ⟨Readable.memStore (Readable.memStore hrA _ _) _ _, ?_⟩
        show memLoad _ (activeAddr g.sc) 64 = _
        rw [memLoad_memStore_kernel E.code _ _ (by decide) (by decide) _ hwA]
        rfl
    · rw [List.mem_singleton] at hxa
      have hx : x ∈ H.metas := hx
      have hxg := hwf.meta_unique hg hx hxa
      subst hxg
      rw [queueMeta_self] at hfx
      simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hfx
      have e8 : (x.addr + 8).toNat = x.addr.toNat + 8 :=
        toNat_add_small (c := 8) (by unfold Memory.userLimit metaBytes at *; omega)
      have e16 : (x.addr + 16).toNat = x.addr.toNat + 16 :=
        toNat_add_small (c := 16) (by unfold Memory.userLimit metaBytes at *; omega)
      have e24 : (x.addr + 0x18).toNat = x.addr.toNat + 24 :=
        toNat_add_small (c := 24) (by unfold Memory.userLimit metaBytes at *; omega)
      have e28 : (x.addr + 0x1c).toNat = x.addr.toNat + 28 :=
        toNat_add_small (c := 28) (by unfold Memory.userLimit metaBytes at *; omega)
      have e32 : (x.addr + 0x20).toNat = x.addr.toNat + 32 :=
        toNat_add_small (c := 32) (by unfold Memory.userLimit metaBytes at *; omega)
      have kx : ∀ f', f' ∈ HeapState.metaFieldsOf x → 16 ≤ f'.addr.toNat - x.addr.toNat →
          x.addr.toNat ≤ f'.addr.toNat → f'.addr.toNat + f'.width ≤ x.addr.toNat + 40 →
          f'.Holds (memStore (memStore m x.addr (pairOf x.addr)) (activeAddr x.sc) x.addr) :=
        fun f' hf' h16 hlo hhi => kept f' (HeapState.mem_fields_meta hx hf')
          (by simp only [NumDisjoint, Field.range]; omega)
          (NumDisjoint.within (show Within f'.range (x.addr, metaBytes) by
            simp only [Within, Field.range]; unfold metaBytes; omega) (activeAddr_within hsc)
            (hwf.struct_ctx hga))
      have hl0 : memLoad (memStore (memStore m x.addr (pairOf x.addr)) (activeAddr x.sc) x.addr)
          x.addr 64 = x.addr := by
        rw [ProvableZdr.Llama2c.load_store_apart hinj1 rfl (by unfold metaBytes at hlow; omega) hlowA
          (NumDisjoint.within (show Within (x.addr, 64 / 8) (x.addr, 128 / 8) by
            simp only [Within]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ hsa)]
        have := load_store128 (pairOf x.addr) hw16 0 (by decide)
        rw [show x.addr + BitVec.ofNat 64 0 = x.addr by simp] at this
        rw [this]; exact punpck_lane0 x.addr
      have hl8 : memLoad (memStore (memStore m x.addr (pairOf x.addr)) (activeAddr x.sc) x.addr)
          (x.addr + 8) 64 = x.addr := by
        rw [ProvableZdr.Llama2c.load_store_apart hinj1 rfl (by rw [e8]; unfold metaBytes at hlow; omega) hlowA
          (NumDisjoint.within (show Within (x.addr + 8, 64 / 8) (x.addr, 128 / 8) by
            simp only [Within]; rw [e8]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ hsa)]
        have h8 : memLoad (memStore m x.addr (pairOf x.addr)) (x.addr + 8) 64 =
            (pairOf x.addr).extractLsb' 64 64 := load_store128 (pairOf x.addr) hw16 8 (by decide)
        rw [h8]
        exact punpck_lane1 x.addr
      rcases hfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show Readable _ x.addr 8 ∧ memLoad _ x.addr 64 = _
        exact ⟨Readable.memStore (Readable.memStore (hrd.sub (Nat.le_refl _)
          (by unfold metaBytes; omega)) _ _) _ _, hl0.trans (BitVec.setWidth_eq _).symm⟩
      · show Readable _ (x.addr + 8) 8 ∧ memLoad _ (x.addr + 8) 64 = _
        refine ⟨Readable.memStore (Readable.memStore (hrd.sub (by rw [e8]; omega)
          (by rw [e8]; unfold metaBytes; omega)) _ _) _ _, ?_⟩
        exact hl8.trans (BitVec.setWidth_eq _).symm
      all_goals
        apply kx _ (by simp [HeapState.metaFieldsOf]) <;> simp only <;>
          first
          | (rw [e16]; omega)
          | (rw [e24]; omega)
          | (rw [e28]; omega)
          | (rw [e32]; omega)
  · exact ⟨Readable.memStore (Readable.memStore (hmem.rw r hr' hrw).1 _ _) _ _,
      Writable.memStore (Writable.memStore (hmem.rw r hr' hrw).2 _ _) _ _⟩
  · exact ⟨Readable.memStore (Readable.memStore hmem.ctxRW.1 _ _) _ _,
      Writable.memStore (Writable.memStore hmem.ctxRW.2 _ _) _ _⟩

/-- **One field of one meta**: storing `val` at offset `o` of the meta `x` realises
`H.updMetas φ`, where `φ` changes `x` (only) in the field there and keeps every other field of
`x` apart from the store. -/
theorem HeapMem.storeField {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {x : Meta} (hx : x ∈ H.metas) {φ : Meta → Meta}
    (hφ : ∀ y, SameShape y (φ y)) (hid : ∀ y, y.addr ∉ [x.addr] → φ y = y)
    {a : BitVec 64} {w : Nat} (hw : 8 * w ≤ 128) {val : BitVec (8 * w)}
    (ha : x.addr.toNat ≤ a.toNat) (haw : a.toNat + w ≤ x.addr.toNat + metaBytes)
    (hnew : ∀ f ∈ HeapState.metaFieldsOf (φ x),
      (f ∈ HeapState.metaFieldsOf x ∧ NumDisjoint f.range (a, w)) ∨
        (f.addr = a ∧ f.width = w ∧ f.value.setWidth (8 * w) = val)) :
    HeapMem E (memStore m a val) (H.updMetas φ) := by
  have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
  have hlow := hwf.struct_low hxa
  obtain ⟨hrd, hwr⟩ := HeapInv.struct_writable hwf hmem hxa
  have hwa : Writable E.code m a w := hwr.sub ha haw
  have hk := KeptBytes.store m a val
  have hW : ∀ w' ∈ [(a, 8 * w / 8)], w'.1.toNat + w'.2 ≤ Memory.userLimit := by
    intro w' hw'; rw [List.mem_singleton] at hw'; subst hw'; simp only
    rw [show 8 * w / 8 = w by omega]; omega
  have hwithin : Within (a, w) (x.addr, metaBytes) := ⟨ha, haw⟩
  have hF := hmem.fields
  have kept : ∀ f ∈ H.fields, NumDisjoint f.range (a, w) → f.Holds (memStore m a val) :=
    fun f hf hd => (hF f hf).of_kept hinj hk fun w' hw' => by
      rw [List.mem_singleton] at hw'; subst hw'
      exact ⟨hW _ (List.mem_singleton_self _), by rw [show 8 * w / 8 = w by omega]; exact hd⟩
  refine ⟨fun f hf => ?_, fun r hr hrw => ?_, ?_⟩
  · rcases HeapState.mem_fields_updMetas hφ hid (hwf.meta_not_free hx) hf with h | h | ⟨y, hy, hya, hfy⟩
    · exact kept f (HeapState.fieldsWithout_sub h) (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        hwithin (hwf.fieldsWithout_apart (List.mem_singleton_self _) hxa h))
    · have hfH : f ∈ H.fields := by
        unfold HeapState.fields; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      exact kept f hfH (NumDisjoint.within (ctxField_within h) hwithin (hwf.struct_ctx hxa).symm)
    · rw [List.mem_singleton] at hya
      have hyx := hwf.meta_unique hx hy hya
      subst hyx
      rcases hnew f hfy with ⟨hfx, hd⟩ | ⟨haddr, hwidth, hval⟩
      · exact kept f (HeapState.mem_fields_meta hy hfx) hd
      · refine ⟨?_, ?_⟩
        · rw [haddr, hwidth]; exact Readable.memStore (hrd.sub ha haw) _ _
        · rw [haddr, hwidth, hval]
          exact memLoad_memStore_kernel E.code m a (by omega) hw val
            (by rw [show 8 * w / 8 = w by omega]; exact hwa)
  · exact ⟨Readable.memStore (hmem.rw r hr hrw).1 _ _, Writable.memStore (hmem.rw r hr hrw).2 _ _⟩
  · exact ⟨Readable.memStore hmem.ctxRW.1 _ _, Writable.memStore hmem.ctxRW.2 _ _⟩

/-- `HeapMem` does not see a ring replaced by one with the same head. -/
theorem HeapMem.setRing_sameHead {m : KernelData} (hmem : HeapMem E m H) {sc : Nat}
    {r : List (BitVec 64)} (hh : r.headD 0 = H.active sc) : HeapMem E m (H.setRing sc r) := by
  have hc : (H.setRing sc r).ctxFields = H.ctxFields := by
    unfold HeapState.ctxFields
    congr 2
    apply List.map_congr_left
    intro i _
    by_cases his : i = sc
    · subst his
      have e : (H.setRing i r).active i = r.headD 0 := by simp [HeapState.active, HeapState.setRing]
      rw [e, hh]
    · simp [HeapState.active, HeapState.setRing, his]
  refine ⟨fun f hf => hmem.fields f ?_, hmem.rw, hmem.ctxRW⟩
  rw [HeapState.fields_setRing, hc] at hf
  exact hf

/-- Set the meta at `a`'s `prev` (`setPrevOf`) or `next` (`setNextOf`). -/
def setPrevOf (a v : BitVec 64) (y : Meta) : Meta := if y.addr = a then { y with prev := v } else y
def setNextOf (a v : BitVec 64) (y : Meta) : Meta := if y.addr = a then { y with next := v } else y

theorem setPrevOf_shape (a v : BitVec 64) (y : Meta) : SameShape y (setPrevOf a v y) := by
  unfold setPrevOf; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem setNextOf_shape (a v : BitVec 64) (y : Meta) : SameShape y (setNextOf a v y) := by
  unfold setNextOf; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem mem_updMetas {H : HeapState} {Φ : Meta → Meta} {x : Meta} (hx : x ∈ H.metas) :
    Φ x ∈ (H.updMetas Φ).metas := List.mem_map_of_mem hx

/-- Storing a meta's `prev`. -/
theorem HeapMem.setPrev {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {x : Meta} (hx : x ∈ H.metas) (v : BitVec 64) :
    HeapMem E (memStore m x.addr v) (H.updMetas (setPrevOf x.addr v)) := by
  have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
  have hlow := hwf.struct_low hxa
  have e : ∀ c : Nat, c < 40 → (x.addr + BitVec.ofNat 64 c).toNat = x.addr.toNat + c :=
    fun c hc => toNat_add_small (by unfold Memory.userLimit metaBytes at *; omega)
  refine HeapMem.storeField hwf hmem hinj hx (setPrevOf_shape x.addr v)
    (fun y hy => by unfold setPrevOf; simp [show y.addr ≠ x.addr by simpa using hy]) (w := 8)
    (by decide) (Nat.le_refl _) (by unfold metaBytes; omega) fun f hf => ?_
  have hpx : setPrevOf x.addr v x = { x with prev := v } := by unfold setPrevOf; simp
  rw [hpx] at hf
  simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨rfl, rfl, BitVec.setWidth_eq _⟩
  all_goals
    refine Or.inl ⟨by simp [HeapState.metaFieldsOf], ?_⟩
    simp only [NumDisjoint, Field.range]
    first
    | (rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e 8 (by decide)]; omega)
    | (rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e 16 (by decide)]; omega)
    | (rw [show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
    | (rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
    | (rw [show (0x20 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e 0x20 (by decide)]; omega)

/-- Storing a meta's `next`. -/
theorem HeapMem.setNext {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {x : Meta} (hx : x ∈ H.metas) (v : BitVec 64) :
    HeapMem E (memStore m (x.addr + 8) v) (H.updMetas (setNextOf x.addr v)) := by
  have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
  have hlow := hwf.struct_low hxa
  have e : ∀ c : Nat, c < 40 → (x.addr + BitVec.ofNat 64 c).toNat = x.addr.toNat + c :=
    fun c hc => toNat_add_small (by unfold Memory.userLimit metaBytes at *; omega)
  have e8 : (x.addr + 8).toNat = x.addr.toNat + 8 := e 8 (by decide)
  refine HeapMem.storeField hwf hmem hinj hx (setNextOf_shape x.addr v)
    (fun y hy => by unfold setNextOf; simp [show y.addr ≠ x.addr by simpa using hy]) (w := 8)
    (by decide) (by rw [e8]; omega) (by rw [e8]; unfold metaBytes; omega) fun f hf => ?_
  have hpx : setNextOf x.addr v x = { x with next := v } := by unfold setNextOf; simp
  rw [hpx] at hf
  simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by simp [HeapState.metaFieldsOf], by simp only [NumDisjoint, Field.range]; rw [e8]; omega⟩
  · exact Or.inr ⟨rfl, rfl, BitVec.setWidth_eq _⟩
  all_goals
    refine Or.inl ⟨by simp [HeapState.metaFieldsOf], ?_⟩
    simp only [NumDisjoint, Field.range]
    rw [e8]
    first
    | (rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e 16 (by decide)]; omega)
    | (rw [show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
    | (rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
    | (rw [show (0x20 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e 0x20 (by decide)]; omega)

theorem updMetas_updMetas (H : HeapState) (Φ Ψ : Meta → Meta) :
    (H.updMetas Φ).updMetas Ψ = H.updMetas (Ψ ∘ Φ) := by
  unfold HeapState.updMetas; simp [List.map_map]

theorem setPrevOf_addr (a v : BitVec 64) (y : Meta) : (setPrevOf a v y).addr = y.addr := by
  unfold setPrevOf; split <;> rfl
theorem setNextOf_addr (a v : BitVec 64) (y : Meta) : (setNextOf a v y).addr = y.addr := by
  unfold setNextOf; split <;> rfl

/-- **`queue` into a non-empty ring** (`b10`): `g->next = head; g->prev = tail;
tail->next = g; head->prev = g`. -/
theorem HeapMem.queueCons {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {g hdm tlm : Meta} (hg : g ∈ H.metas) (hh : hdm ∈ H.metas)
    (ht : tlm ∈ H.metas) (hgh : g.addr ≠ hdm.addr) (hgt : g.addr ≠ tlm.addr)
    (hne : H.rings g.sc ≠ []) (hr : (H.rings g.sc).headD g.addr = hdm.addr)
    (hrt : (H.rings g.sc).getLastD g.addr = tlm.addr) :
    HeapMem E (memStore (memStore (memStore (memStore m (g.addr + 8) hdm.addr) g.addr tlm.addr)
      (tlm.addr + 8) g.addr) hdm.addr g.addr) (queueState H g) := by
  have hhead : (H.rings g.sc ++ [g.addr]).headD 0 = H.active g.sc := by
    unfold HeapState.active
    cases h : H.rings g.sc with
    | nil => exact absurd h hne
    | cons a l => rfl
  have hmem1 := hmem.setRing_sameHead hhead
  have hl1 := hwf.setRing g.sc (H.rings g.sc ++ [g.addr])
  have hg1 : g ∈ (H.setRing g.sc (H.rings g.sc ++ [g.addr])).metas := hg
  have hh1 : hdm ∈ (H.setRing g.sc (H.rings g.sc ++ [g.addr])).metas := hh
  have ht1 : tlm ∈ (H.setRing g.sc (H.rings g.sc ++ [g.addr])).metas := ht
  -- 1. g->next = head
  have hm2 := HeapMem.setNext hl1 hmem1 hinj hg1 hdm.addr
  have hl2 := hl1.updMetas (setNextOf_shape g.addr hdm.addr)
  have hk2 := KeptBytes.store m (g.addr + 8) hdm.addr
  have hinj2 := hinj.of_space hk2.space
  -- 2. g->prev = tail
  have hg2 := mem_updMetas (Φ := setNextOf g.addr hdm.addr) hg1
  have hm3 := HeapMem.setPrev hl2 hm2 hinj2 hg2 tlm.addr
  rw [setNextOf_addr] at hm3
  have hl3 := hl2.updMetas (setPrevOf_shape g.addr tlm.addr)
  have hinj3 := hinj2.of_space (KeptBytes.store _ g.addr tlm.addr).space
  -- 3. tail->next = g
  have ht3 : tlm ∈ (((H.setRing g.sc (H.rings g.sc ++ [g.addr])).updMetas
      (setNextOf g.addr hdm.addr)).updMetas (setPrevOf g.addr tlm.addr)).metas := by
    have := mem_updMetas (Φ := setPrevOf g.addr tlm.addr)
      (mem_updMetas (Φ := setNextOf g.addr hdm.addr) ht1)
    rwa [show setPrevOf g.addr tlm.addr (setNextOf g.addr hdm.addr tlm) = tlm by
      unfold setPrevOf setNextOf; simp [Ne.symm hgt]] at this
  have hm4 := HeapMem.setNext hl3 hm3 hinj3 ht3 g.addr
  have hl4 := hl3.updMetas (setNextOf_shape tlm.addr g.addr)
  have hinj4 := hinj3.of_space (KeptBytes.store _ (tlm.addr + 8) g.addr).space
  -- 4. head->prev = g
  have hh4 : setNextOf tlm.addr g.addr hdm ∈ ((((H.setRing g.sc (H.rings g.sc ++ [g.addr])).updMetas
      (setNextOf g.addr hdm.addr)).updMetas (setPrevOf g.addr tlm.addr)).updMetas
      (setNextOf tlm.addr g.addr)).metas := by
    have := mem_updMetas (Φ := setNextOf tlm.addr g.addr) (mem_updMetas
      (Φ := setPrevOf g.addr tlm.addr) (mem_updMetas (Φ := setNextOf g.addr hdm.addr) hh1))
    rwa [show setPrevOf g.addr tlm.addr (setNextOf g.addr hdm.addr hdm) = hdm by
      unfold setPrevOf setNextOf; simp [Ne.symm hgh]] at this
  have hm5 := HeapMem.setPrev hl4 hm4 hinj4 hh4 g.addr
  rw [setNextOf_addr] at hm5
  -- the composite update is `queueMeta`
  have hfun : setPrevOf hdm.addr g.addr ∘ setNextOf tlm.addr g.addr ∘ setPrevOf g.addr tlm.addr ∘
      setNextOf g.addr hdm.addr = queueMeta g hdm.addr tlm.addr := by
    funext y
    simp only [Function.comp]
    unfold setPrevOf setNextOf queueMeta
    have hhg := Ne.symm hgh
    have htg := Ne.symm hgt
    by_cases h1 : y.addr = g.addr
    · simp [h1, hgh, hgt]
    · by_cases h2 : y.addr = hdm.addr
      · by_cases h3 : y.addr = tlm.addr
        · have h23 : hdm.addr = tlm.addr := h2.symm.trans h3
          simp [h1, h2, h3, hhg, htg, h23]
        · have h23 : hdm.addr ≠ tlm.addr := fun h => h3 (h2.trans h)
          simp [h1, h2, h3, hhg, htg, h23]
      · by_cases h3 : y.addr = tlm.addr
        · have h32 : tlm.addr ≠ hdm.addr := fun h => h2 (h3.trans h)
          simp [h1, h2, h3, hhg, htg, h32]
        · simp [h1, h2, h3]
  unfold queueState
  rw [hr, hrt, ← hfun]
  simp only [updMetas_updMetas] at hm5
  exact hm5

end ProvableZdr.Mallocng
