import ProvableZdr.Mallocng.MemOps

/-!
# The memory side of `free_group` and `free_meta`

The stores of `nontrivial_free`'s release path, each shown to realise its abstract update
(`Model.lean`): a ring head (`setActive`), both links of a meta at once (`storeLinks`, the
16-byte `movups`), the unpinned context counters (`ctxScratch`: `usage_by_class`, `seq`,
`unmap_seq`), and the release itself (`dropMeta`, `freeQueue`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

/-! ## Sorting fields -/

theorem HeapState.fieldsWithout_nil (H : HeapState) :
    H.fieldsWithout [] = rodataFields ++ globalFields ++ H.areaFields ++ H.metaFields ++
      H.freeMetaFields ++ H.groupFields ++ H.slotFields ++ H.tailFields := by
  unfold HeapState.fieldsWithout HeapState.metaFields HeapState.freeMetaFields
  rw [List.filter_eq_self.2 (fun _ _ => by simp), List.filter_eq_self.2 (fun _ _ => by simp)]

/-- A field of `H` is the context's or one of `fieldsWithout []`. -/
theorem HeapState.fields_cases {f : Field} (hf : f ∈ H.fields) :
    f ∈ H.ctxFields ∨ f ∈ H.fieldsWithout [] := by
  rw [HeapState.fieldsWithout_nil]
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf ⊢
  rcases hf with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

theorem HeapState.mem_fields_setRing {sc : Nat} {r : List (BitVec 64)} {f : Field}
    (hf : f ∈ (H.setRing sc r).fields) :
    f ∈ (H.setRing sc r).ctxFields ∨ f ∈ H.fieldsWithout [] := by
  rcases HeapState.fields_cases hf with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem HeapState.ctx_mem_fields {f : Field} (hf : f ∈ H.ctxFields) : f ∈ H.fields := by
  unfold HeapState.fields; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))

/-! ## A ring head -/

/-- **`ctx.active[sc] = head`**: storing the head of a new ring `r` realises `H.setRing sc r`. -/
theorem HeapMem.setActive {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {sc : Nat} (hsc : sc < 48) (r : List (BitVec 64)) :
    HeapMem E (memStore m (activeAddr sc) (r.headD 0)) (H.setRing sc r) := by
  have hk := KeptBytes.store m (activeAddr sc) (r.headD 0)
  have hlowA : (activeAddr sc).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [activeAddr_toNat hsc]; unfold Memory.userLimit; omega
  have hwA : Writable E.code m (activeAddr sc) 8 :=
    hmem.ctxRW.2.sub (activeAddr_within hsc).1 (activeAddr_within hsc).2
  have hrA : Readable m (activeAddr sc) 8 :=
    hmem.ctxRW.1.sub (activeAddr_within hsc).1 (activeAddr_within hsc).2
  have kept : ∀ f ∈ H.fields, NumDisjoint f.range (activeAddr sc, 8) →
      f.Holds (memStore m (activeAddr sc) (r.headD 0)) :=
    fun f hf h => (hmem.fields f hf).of_kept hinj hk fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact ⟨hlowA, h⟩
  refine ⟨fun f hf => ?_, fun r' hr' hrw => ?_, ?_⟩
  · rcases HeapState.mem_fields_setRing hf with h | h
    · rcases mem_ctxFields_setRing' hsc h with ⟨hc, hca⟩ | rfl
      · exact kept f (HeapState.ctx_mem_fields hc) hca
      · refine ⟨Readable.memStore hrA _ _, ?_⟩
        show memLoad _ (activeAddr sc) 64 = _
        rw [memLoad_memStore_kernel E.code _ _ (by decide) (by decide) _ hwA]
        exact (BitVec.setWidth_eq _).symm
    · exact kept f (HeapState.fieldsWithout_sub h) (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        (activeAddr_within hsc) (hwf.fieldsWithout_ctx h))
  · exact ⟨Readable.memStore (hmem.rw r' hr' hrw).1 _ _, Writable.memStore (hmem.rw r' hr' hrw).2 _ _⟩
  · exact ⟨Readable.memStore hmem.ctxRW.1 _ _, Writable.memStore hmem.ctxRW.2 _ _⟩

/-! ## Both links of a meta -/

/-- The meta at `a` with the links a 16-byte store of `V` at `a` gives it. -/
def linksOf (a : BitVec 64) (V : BitVec 128) (y : Meta) : Meta :=
  if y.addr = a then { y with prev := V.extractLsb' 0 64, next := V.extractLsb' 64 64 } else y

theorem linksOf_shape (a : BitVec 64) (V : BitVec 128) (y : Meta) : SameShape y (linksOf a V y) := by
  unfold linksOf; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem linksOf_addr (a : BitVec 64) (V : BitVec 128) (y : Meta) : (linksOf a V y).addr = y.addr := by
  unfold linksOf; split <;> rfl

/-- **`movups [x], V`**: one 16-byte store of both links of the meta `x`. -/
theorem HeapMem.storeLinks {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {x : Meta} (hx : x ∈ H.metas) (V : BitVec 128) :
    HeapMem E (memStore m x.addr V) (H.updMetas (linksOf x.addr V)) := by
  have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
  have hlow := hwf.struct_low hxa
  obtain ⟨hrd, hwr⟩ := HeapInv.struct_writable hwf hmem hxa
  have hw16 : Writable E.code m x.addr 16 := hwr.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  have hk := KeptBytes.store m x.addr V
  have e8 : (x.addr + 8).toNat = x.addr.toNat + 8 :=
    toNat_add_small (c := 8) (by unfold Memory.userLimit metaBytes at *; omega)
  have kept : ∀ f ∈ H.fields, NumDisjoint f.range (x.addr, 16) → f.Holds (memStore m x.addr V) :=
    fun f hf h => (hmem.fields f hf).of_kept hinj hk fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨by simp only; unfold metaBytes at hlow; omega, h⟩
  have w16 : Within (x.addr, 16) (x.addr, metaBytes) := by
    simp only [Within]; unfold metaBytes; omega
  refine ⟨fun f hf => ?_, fun r hr hrw => ?_, ?_⟩
  · rcases HeapState.mem_fields_updMetas (linksOf_shape x.addr V) (as := [x.addr])
      (fun y hy => by unfold linksOf; exact ite_eq_right_iff.2 fun h => absurd h (by simpa using hy))
      (hwf.meta_not_free hx) hf with h | h | ⟨y, hy, hya, hfy⟩
    · exact kept f (HeapState.fieldsWithout_sub h) (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        w16 (hwf.fieldsWithout_apart (List.mem_singleton_self _) hxa h))
    · exact kept f (HeapState.ctx_mem_fields h) (NumDisjoint.within (ctxField_within h) w16
        (hwf.struct_ctx hxa).symm)
    · rw [List.mem_singleton] at hya
      have hyx := hwf.meta_unique hx hy hya
      subst hyx
      have hfy' : f ∈ HeapState.metaFieldsOf
          { y with prev := V.extractLsb' 0 64, next := V.extractLsb' 64 64 } := by
        unfold linksOf at hfy; rwa [ite_eq_left_iff.2 (fun h => absurd rfl h)] at hfy
      simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hfy'
      have kx : ∀ f', f' ∈ HeapState.metaFieldsOf y → 16 ≤ f'.addr.toNat - y.addr.toNat →
          y.addr.toNat ≤ f'.addr.toNat → f'.addr.toNat + f'.width ≤ y.addr.toNat + 40 →
          f'.Holds (memStore m y.addr V) :=
        fun f' hf' h16 hlo hhi => kept f' (HeapState.mem_fields_meta hy hf')
          (by simp only [NumDisjoint, Field.range]; omega)
      have e16 : (y.addr + 16).toNat = y.addr.toNat + 16 :=
        toNat_add_small (c := 16) (by unfold Memory.userLimit metaBytes at *; omega)
      have e24 : (y.addr + 0x18).toNat = y.addr.toNat + 24 :=
        toNat_add_small (c := 24) (by unfold Memory.userLimit metaBytes at *; omega)
      have e28 : (y.addr + 0x1c).toNat = y.addr.toNat + 28 :=
        toNat_add_small (c := 28) (by unfold Memory.userLimit metaBytes at *; omega)
      have e32 : (y.addr + 0x20).toNat = y.addr.toNat + 32 :=
        toNat_add_small (c := 32) (by unfold Memory.userLimit metaBytes at *; omega)
      rcases hfy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show Readable _ y.addr 8 ∧ memLoad _ y.addr 64 = _
        refine ⟨Readable.memStore (hrd.sub (Nat.le_refl _) (by unfold metaBytes; omega)) _ _, ?_⟩
        have := load_store128 V hw16 0 (by decide)
        rw [show y.addr + BitVec.ofNat 64 0 = y.addr by simp] at this
        rw [this]; exact (BitVec.setWidth_eq _).symm
      · show Readable _ (y.addr + 8) 8 ∧ memLoad _ (y.addr + 8) 64 = _
        refine ⟨Readable.memStore (hrd.sub (by rw [e8]; omega) (by rw [e8]; unfold metaBytes; omega))
          _ _, ?_⟩
        exact (load_store128 V hw16 8 (by decide)).trans (BitVec.setWidth_eq _).symm
      all_goals
        apply kx _ (by simp [HeapState.metaFieldsOf]) <;> simp only <;>
          first
          | (rw [e16]; omega)
          | (rw [e24]; omega)
          | (rw [e28]; omega)
          | (rw [e32]; omega)
  · exact ⟨Readable.memStore (hmem.rw r hr hrw).1 _ _, Writable.memStore (hmem.rw r hr hrw).2 _ _⟩
  · exact ⟨Readable.memStore hmem.ctxRW.1 _ _, Writable.memStore hmem.ctxRW.2 _ _⟩

/-! ## `dequeue` -/

theorem SameShape.trans {a b c : Meta} (h₁ : SameShape a b) (h₂ : SameShape b c) :
    SameShape a c :=
  ⟨h₂.addr.trans h₁.addr, h₂.group.trans h₁.group, h₂.word.trans h₁.word,
    h₂.activeByte.trans h₁.activeByte⟩

theorem updMetas_congr {Φ Ψ : Meta → Meta} (h : ∀ y ∈ H.metas, Φ y = Ψ y) :
    H.updMetas Φ = H.updMetas Ψ := by
  unfold HeapState.updMetas; rw [List.map_congr_left h]

theorem setRing_updMetas (H : HeapState) (sc : Nat) (r : List (BitVec 64)) (Φ : Meta → Meta) :
    (H.updMetas Φ).setRing sc r = (H.setRing sc r).updMetas Φ := rfl

theorem zero_lo : (0 : BitVec 128).extractLsb' 0 64 = 0 := by decide
theorem zero_hi : (0 : BitVec 128).extractLsb' 64 64 = 0 := by decide

/-- The neighbours' stores of `dequeue`: `m->prev->next = m->next; m->next->prev = m->prev`. -/
theorem HeapMem.unlinkNeighbours {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {g pm nm : Meta} (hp : pm ∈ H.metas) (hn : nm ∈ H.metas)
    (hpa : pm.addr = g.prev) (hna : nm.addr = g.next) :
    HeapMem E (memStore (memStore m (g.prev + 8) g.next) g.next g.prev)
      (H.updMetas (setPrevOf g.next g.prev ∘ setNextOf g.prev g.next)) := by
  have h1 := HeapMem.setNext hwf hmem hinj hp g.next
  rw [hpa] at h1
  have hl1 := hwf.updMetas (setNextOf_shape g.prev g.next)
  have hn1 : setNextOf g.prev g.next nm ∈ (H.updMetas (setNextOf g.prev g.next)).metas :=
    mem_updMetas hn
  have hinj1 := hinj.of_space (KeptBytes.store m (g.prev + 8) g.next).space
  have h2 := HeapMem.setPrev hl1 h1 hinj1 hn1 g.prev
  rw [setNextOf_addr, hna, updMetas_updMetas] at h2
  exact h2

set_option linter.unusedSimpArgs false in
theorem dequeue_comp {g : Meta} (hpg : g.prev ≠ g.addr) (hng : g.next ≠ g.addr) :
    linksOf g.addr 0 ∘ (setPrevOf g.next g.prev ∘ setNextOf g.prev g.next) = dequeueMeta g := by
  funext y
  simp only [Function.comp]
  unfold linksOf setPrevOf setNextOf dequeueMeta
  by_cases h1 : y.addr = g.addr
  · have h2 : y.addr ≠ g.prev := by rw [h1]; exact Ne.symm hpg
    have h3 : y.addr ≠ g.next := by rw [h1]; exact Ne.symm hng
    simp [h1, Ne.symm hpg, Ne.symm hng, zero_lo, zero_hi]
  · by_cases h2 : y.addr = g.prev <;> by_cases h3 : y.addr = g.next
    · have hpn : g.prev = g.next := h2.symm.trans h3
      have h1' : g.next ≠ g.addr := hng
      simp [h1, h2, h3, hpn, h1']
    · have hpn : g.prev ≠ g.next := fun h => h3 (h2.trans h)
      have h1' : g.prev ≠ g.addr := hpg
      simp [h1, h2, h3, hpn, h1']
    · have hpn : g.next ≠ g.prev := fun h => h2 (h3.trans h)
      have h1' : g.next ≠ g.addr := hng
      simp [h1, h2, h3, hpn, h1']
    · simp [h1, h2, h3]

theorem dequeueState_eq (H : HeapState) {g : Meta} (hpg : g.prev ≠ g.addr)
    (hng : g.next ≠ g.addr) :
    (((H.updMetas (setPrevOf g.next g.prev ∘ setNextOf g.prev g.next)).setRing g.sc
      ((H.rings g.sc).erase g.addr)).updMetas (linksOf g.addr 0)) = dequeueState H g := by
  rw [setRing_updMetas, updMetas_updMetas, dequeue_comp hpg hng]; rfl

theorem unlinked_self {g : Meta} (hpg : g.prev ≠ g.addr) (hng : g.next ≠ g.addr) :
    (setPrevOf g.next g.prev ∘ setNextOf g.prev g.next) g = g := by
  simp only [Function.comp]
  unfold setPrevOf setNextOf
  simp [Ne.symm hpg, Ne.symm hng]

/-- **`dequeue` of a member that is not the head** (b41 after b40): the neighbours are linked,
`g`'s links cleared. -/
theorem HeapMem.dequeueMid {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {g pm nm : Meta} (hg : g ∈ H.metas) (hp : pm ∈ H.metas)
    (hn : nm ∈ H.metas) (hpa : pm.addr = g.prev) (hna : nm.addr = g.next)
    (hpg : g.prev ≠ g.addr) (hng : g.next ≠ g.addr)
    (hhd : ((H.rings g.sc).erase g.addr).headD 0 = H.active g.sc) :
    HeapMem E (memStore (memStore (memStore m (g.prev + 8) g.next) g.next g.prev) g.addr
      (0 : BitVec 128)) (dequeueState H g) := by
  have h2 := HeapMem.unlinkNeighbours hwf hmem hinj hp hn hpa hna
  have h3 := h2.setRing_sameHead (sc := g.sc) (r := (H.rings g.sc).erase g.addr) hhd
  have hl3 := (hwf.updMetas (fun y => (setNextOf_shape g.prev g.next y).trans
    (setPrevOf_shape g.next g.prev _))).setRing g.sc ((H.rings g.sc).erase g.addr)
  have hg3 : g ∈ ((H.updMetas (setPrevOf g.next g.prev ∘ setNextOf g.prev g.next)).setRing g.sc
      ((H.rings g.sc).erase g.addr)).metas := by
    have := mem_updMetas (Φ := setPrevOf g.next g.prev ∘ setNextOf g.prev g.next) hg
    rwa [unlinked_self hpg hng] at this
  have hinj2 := hinj.of_space ((KeptBytes.store m (g.prev + 8) g.next).trans
    (KeptBytes.store _ g.next g.prev)).space
  have h4 := HeapMem.storeLinks hl3 h3 hinj2 hg3 0
  rw [← dequeueState_eq H hpg hng]; exact h4

/-- **`dequeue` of the head of a ring of two or more** (b40, b52, b41): the neighbours are
linked, `ctx.active[sc]` moves to `g->next`, `g`'s links cleared. -/
theorem HeapMem.dequeueHead {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {g pm nm : Meta} (hg : g ∈ H.metas) (hp : pm ∈ H.metas)
    (hn : nm ∈ H.metas) (hpa : pm.addr = g.prev) (hna : nm.addr = g.next)
    (hpg : g.prev ≠ g.addr) (hng : g.next ≠ g.addr) (hsc : g.sc < 48)
    (hhd : ((H.rings g.sc).erase g.addr).headD 0 = g.next) :
    HeapMem E (memStore (memStore (memStore (memStore m (g.prev + 8) g.next) g.next g.prev)
      (activeAddr g.sc) g.next) g.addr (0 : BitVec 128)) (dequeueState H g) := by
  have h2 := HeapMem.unlinkNeighbours hwf hmem hinj hp hn hpa hna
  have hl2 := hwf.updMetas (fun y => (setNextOf_shape g.prev g.next y).trans
    (setPrevOf_shape g.next g.prev _))
  have hinj2 := hinj.of_space ((KeptBytes.store m (g.prev + 8) g.next).trans
    (KeptBytes.store _ g.next g.prev)).space
  have h3 := HeapMem.setActive hl2 h2 hinj2 hsc ((H.rings g.sc).erase g.addr)
  rw [hhd] at h3
  have hl3 := hl2.setRing g.sc ((H.rings g.sc).erase g.addr)
  have hg3 : g ∈ ((H.updMetas (setPrevOf g.next g.prev ∘ setNextOf g.prev g.next)).setRing g.sc
      ((H.rings g.sc).erase g.addr)).metas := by
    have := mem_updMetas (Φ := setPrevOf g.next g.prev ∘ setNextOf g.prev g.next) hg
    rwa [unlinked_self hpg hng] at this
  have hinj3 := hinj2.of_space (KeptBytes.store _ (activeAddr g.sc) g.next).space
  have h4 := HeapMem.storeLinks hl3 h3 hinj3 hg3 0
  rw [← dequeueState_eq H hpg hng]; exact h4

set_option linter.unusedSimpArgs false in
/-- **`dequeue` of the only member** (b28, b41): `ctx.active[sc] = 0`, `g`'s links cleared. -/
theorem HeapMem.dequeueOnly {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {g : Meta} (hg : g ∈ H.metas) (hsc : g.sc < 48)
    (hr : H.rings g.sc = [g.addr]) (hpg : g.prev = g.addr) (hng : g.next = g.addr) :
    HeapMem E (memStore (memStore m (activeAddr g.sc) (0 : BitVec 64)) g.addr (0 : BitVec 128))
      (dequeueState H g) := by
  have h1 := HeapMem.setActive hwf hmem hinj hsc ([] : List (BitVec 64))
  have hl1 := hwf.setRing g.sc []
  have hg1 : g ∈ (H.setRing g.sc []).metas := hg
  have hinj1 := hinj.of_space (KeptBytes.store m (activeAddr g.sc) (0 : BitVec 64)).space
  have h2 := HeapMem.storeLinks hl1 h1 hinj1 hg1 0
  have heq : (H.setRing g.sc []).updMetas (linksOf g.addr 0) = dequeueState H g := by
    unfold dequeueState
    rw [hr, show [g.addr].erase g.addr = [] by simp]
    congr 1; funext y; unfold linksOf dequeueMeta
    by_cases h : y.addr = g.addr
    · simp [h, zero_lo, zero_hi]
    · simp [h, hpg, hng]
  rw [← heq]; exact h2

/-! ## `activate_group` -/

/-- **`activate_group(h)`**: the `cmpxchg` of `freed_mask` (b57), then the store of
`avail_mask` (b58). -/
theorem HeapMem.activate {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {h : Meta} (hh : h ∈ H.metas) :
    HeapMem E (memStore (memStore m (h.addr + 0x1c) (h.freed &&& ~~~(actMask h)))
      (h.addr + 0x18) (h.freed &&& actMask h)) (H.updMetas (activateMeta h.addr)) := by
  have hxa : h.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hh)
  have hlow := hwf.struct_low hxa
  have e : ∀ c : Nat, c < 40 → (h.addr + BitVec.ofNat 64 c).toNat = h.addr.toNat + c :=
    fun c hc => toNat_add_small (by unfold Memory.userLimit metaBytes at *; omega)
  let φ₁ : Meta → Meta := fun y =>
    if y.addr = h.addr then { y with freed := h.freed &&& ~~~(actMask h) } else y
  let φ₂ : Meta → Meta := fun y =>
    if y.addr = h.addr then { y with avail := h.freed &&& actMask h } else y
  have s₁ : ∀ y, SameShape y (φ₁ y) := fun y => by
    show SameShape y (if _ then _ else _); split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have s₂ : ∀ y, SameShape y (φ₂ y) := fun y => by
    show SameShape y (if _ then _ else _); split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have m1 : HeapMem E (memStore m (h.addr + 0x1c) (h.freed &&& ~~~(actMask h))) (H.updMetas φ₁) := by
    refine HeapMem.storeField hwf hmem hinj hh s₁
      (fun y hy => by show (if _ then _ else _) = _; simp [show y.addr ≠ h.addr by simpa using hy])
      (w := 4) (a := h.addr + 0x1c) (val := h.freed &&& ~~~(actMask h)) (by decide)
      (by rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
      (by rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; unfold metaBytes; omega) fun f hf => ?_
    have hp : φ₁ h = { h with freed := h.freed &&& ~~~(actMask h) } := by
      show (if _ then _ else _) = _; simp
    rw [hp] at hf
    simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inl => exact Or.inr ⟨rfl, rfl, setWidth_32 _⟩
    all_goals
      refine Or.inl ⟨by simp [HeapState.metaFieldsOf], ?_⟩
      simp only [NumDisjoint, Field.range]
      first
      | (rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
      | (rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e 8 (by decide),
          show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
      | (rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e 16 (by decide),
          show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
      | (rw [show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide),
          show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
      | (rw [show (0x20 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e 0x20 (by decide),
          show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
  have hl1 := hwf.updMetas s₁
  have hh1 : φ₁ h ∈ (H.updMetas φ₁).metas := mem_updMetas hh
  have ha1 : (φ₁ h).addr = h.addr := (s₁ h).addr
  have hinj1 := hinj.of_space (KeptBytes.store m (h.addr + 0x1c) (h.freed &&& ~~~(actMask h))).space
  have m2 : HeapMem E (memStore (memStore m (h.addr + 0x1c) (h.freed &&& ~~~(actMask h)))
      (h.addr + 0x18) (h.freed &&& actMask h)) ((H.updMetas φ₁).updMetas φ₂) := by
    refine HeapMem.storeField hl1 m1 hinj1 hh1 s₂
      (fun y hy => by
        show (if _ then _ else _) = _
        simp [show y.addr ≠ h.addr by rw [ha1] at hy; simpa using hy])
      (w := 4) (a := h.addr + 0x18) (val := h.freed &&& actMask h) (by decide)
      (by rw [ha1, show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
      (by rw [ha1, show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; unfold metaBytes; omega) fun f hf => ?_
    have hp : φ₂ (φ₁ h) =
        { h with freed := h.freed &&& ~~~(actMask h), avail := h.freed &&& actMask h } := by
      show (if _ then _ else _) = _; simp [φ₁]
    have hp1 : φ₁ h = { h with freed := h.freed &&& ~~~(actMask h) } := by
      show (if _ then _ else _) = _; simp
    rw [hp] at hf
    rw [hp1]
    simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inl => exact Or.inr ⟨rfl, rfl, setWidth_32 _⟩
    all_goals
      refine Or.inl ⟨by simp [HeapState.metaFieldsOf], ?_⟩
      simp only [NumDisjoint, Field.range]
      first
      | (rw [show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
      | (rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e 8 (by decide),
          show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
      | (rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e 16 (by decide),
          show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
      | (rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide),
          show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
      | (rw [show (0x20 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e 0x20 (by decide),
          show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
  rw [updMetas_updMetas] at m2
  have hc : H.updMetas (φ₂ ∘ φ₁) = H.updMetas (activateMeta h.addr) := by
    apply updMetas_congr
    intro y hy
    by_cases hya : y.addr = h.addr
    · have := hwf.meta_unique hh hy hya
      subst this
      simp [φ₁, φ₂, activateMeta]
    · simp [φ₁, φ₂, activateMeta, hya]
  rw [← hc]; exact m2

/-! ## `free_group`'s release -/

theorem HeapState.ctxFields_dropMeta (H : HeapState) (g : Meta) :
    (dropMeta H g).ctxFields = H.ctxFields := rfl

theorem HeapState.slotsOf_dropMeta_sub {g : Meta} {a : BitVec 64} {s : Slot}
    (hs : s ∈ (dropMeta H g).slotsOf a) : s ∈ H.slotsOf a := by
  unfold HeapState.slotsOf dropMeta at *
  simp only [List.mem_filter] at hs ⊢
  exact ⟨hs.1.1, hs.2⟩

/-- Every field of the heap after `dropMeta` was a field before. -/
theorem HeapState.fields_dropMeta_sub {g : Meta} {f : Field} (hf : f ∈ (dropMeta H g).fields) :
    f ∈ H.fields := by
  unfold HeapState.fields at hf ⊢
  simp only [List.mem_append] at hf ⊢
  rcases hf with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · unfold HeapState.metaFields dropMeta at h
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, (List.mem_filter.1 hx).1,
      hfx⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · unfold HeapState.groupFields dropMeta at h
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, (List.mem_filter.1 hx).1, hfx⟩)))
  · unfold HeapState.slotFields dropMeta at h
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, (List.mem_filter.1 hx).1, hfx⟩))
  · unfold HeapState.tailFields at h ⊢
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.1 hfx
    have hx' : x ∈ H.metas := by unfold dropMeta at hx; exact (List.mem_filter.1 hx).1
    exact Or.inr (List.mem_flatMap.2 ⟨x, hx', List.mem_flatMap.2
      ⟨s, HeapState.slotsOf_dropMeta_sub hs, hfs⟩⟩)

theorem HeapMem.dropped {m : KernelData} (hmem : HeapMem E m H) (g : Meta) :
    HeapMem E m (dropMeta H g) :=
  ⟨fun f hf => hmem.fields f (HeapState.fields_dropMeta_sub hf), hmem.rw, hmem.ctxRW⟩

theorem HeapState.groupZone_dropMeta_sub {g : Meta} {f : Field}
    (hf : f ∈ (dropMeta H g).groupZoneFields) : f ∈ H.groupZoneFields := by
  unfold HeapState.groupZoneFields at hf ⊢
  simp only [List.mem_append] at hf ⊢
  rcases hf with (h | h) | h
  · unfold HeapState.groupFields dropMeta at h
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    exact Or.inl (Or.inl (List.mem_flatMap.2 ⟨x, (List.mem_filter.1 hx).1, hfx⟩))
  · unfold HeapState.slotFields dropMeta at h
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, (List.mem_filter.1 hx).1, hfx⟩))
  · unfold HeapState.tailFields at h ⊢
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.1 hfx
    have hx' : x ∈ H.metas := by unfold dropMeta at hx; exact (List.mem_filter.1 hx).1
    exact Or.inr (List.mem_flatMap.2 ⟨x, hx', List.mem_flatMap.2
      ⟨s, HeapState.slotsOf_dropMeta_sub hs, hfs⟩⟩)

theorem HeapState.addrs_dropMeta_sublist (H : HeapState) (g : Meta) :
    ((dropMeta H g).metaAddrs ++ (dropMeta H g).freeAddrs).Sublist (H.metaAddrs ++ H.freeAddrs) := by
  unfold HeapState.metaAddrs HeapState.freeAddrs dropMeta
  exact List.Sublist.append (List.filter_sublist.map _) (List.Sublist.refl _)

theorem HeapLayout.dropped (hl : HeapLayout E H) (g : Meta) : HeapLayout E (dropMeta H g) :=
  ⟨hl.areaAligned, hl.areaRegion,
    fun a ha => hl.issued a ((HeapState.addrs_dropMeta_sublist H g).subset ha),
    (HeapState.addrs_dropMeta_sublist H g).nodup hl.metasNodup, hl.regionsDisjoint, hl.regionsLow,
    hl.regionsForeign, hl.regionsCtx,
    fun f hf => hl.groupZone f (HeapState.groupZone_dropMeta_sub hf), hl.staticApart⟩

/-! ## A meta slot no object uses -/

/-- `H` with one more free meta at `a` (links 0): a device for reasoning about the unused slot
`a` with the lemmas about structs. -/
def plusFree (H : HeapState) (a : BitVec 64) : HeapState :=
  { H with frees := H.frees ++ [⟨a, 0, 0⟩] }

theorem HeapState.addrs_plusFree (H : HeapState) (a : BitVec 64) :
    (plusFree H a).metaAddrs ++ (plusFree H a).freeAddrs = (H.metaAddrs ++ H.freeAddrs) ++ [a] := by
  unfold plusFree HeapState.metaAddrs HeapState.freeAddrs; simp

theorem HeapLayout.addFree (hl : HeapLayout E H) {a : BitVec 64} (hiss : H.Issued a)
    (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) : HeapLayout E (plusFree H a) := by
  refine ⟨hl.areaAligned, hl.areaRegion, fun x hx => ?_, ?_, hl.regionsDisjoint, hl.regionsLow,
    hl.regionsForeign, hl.regionsCtx, hl.groupZone, hl.staticApart⟩
  · rw [HeapState.addrs_plusFree] at hx
    rcases List.mem_append.1 hx with h | h
    · exact hl.issued x h
    · rw [List.mem_singleton] at h; subst h; exact hiss
  · rw [HeapState.addrs_plusFree]
    refine List.nodup_append.2 ⟨hl.metasNodup, by simp, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy
    exact fun h => hnot (h ▸ hx)

theorem HeapState.fieldsWithout_plusFree {a : BitVec 64} (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) :
    (plusFree H a).fieldsWithout [a] = H.fieldsWithout [] := by
  unfold HeapState.fieldsWithout plusFree
  have e1 : H.metas.filter (fun x => decide (x.addr ∉ [a])) = H.metas :=
    List.filter_eq_self.2 fun x hx => by
      simp only [List.mem_singleton, decide_eq_true_eq]
      exact fun h => hnot (h ▸ List.mem_append_left _ (List.mem_map_of_mem hx))
  have e2 : (H.frees ++ [(⟨a, 0, 0⟩ : FreeMeta)]).filter (fun x => decide (x.addr ∉ [a])) =
      H.frees := by
    rw [List.filter_append, List.filter_eq_self.2 fun x hx => by
      simp only [List.mem_singleton, decide_eq_true_eq]
      exact fun h => hnot (h ▸ List.mem_append_right _ (List.mem_map_of_mem hx))]
    simp
  have e3 : H.metas.filter (fun x => decide (x.addr ∉ ([] : List (BitVec 64)))) = H.metas :=
    List.filter_eq_self.2 fun _ _ => by simp
  have e4 : H.frees.filter (fun x => decide (x.addr ∉ ([] : List (BitVec 64)))) = H.frees :=
    List.filter_eq_self.2 fun _ _ => by simp
  simp only [e1, e2, e3, e4]
  rfl

/-- **Every field is apart from a meta slot no object uses.** -/
theorem HeapLayout.unused_apart (hl : HeapLayout E H) {a : BitVec 64} (hiss : H.Issued a)
    (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) {f : Field} (hf : f ∈ H.fields) :
    NumDisjoint f.range (a, metaBytes) := by
  have hl' := hl.addFree hiss hnot
  have ha : a ∈ (plusFree H a).metaAddrs ++ (plusFree H a).freeAddrs := by
    rw [HeapState.addrs_plusFree]; exact List.mem_append_right _ (List.mem_singleton_self a)
  rcases HeapState.fields_cases hf with h | h
  · exact NumDisjoint.within (ctxField_within h) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (hl'.struct_ctx ha).symm
  · rw [← HeapState.fieldsWithout_plusFree hnot] at h
    exact hl'.fieldsWithout_apart (List.mem_singleton_self a) ha h

theorem HeapLayout.unused_low (hl : HeapLayout E H) {a : BitVec 64} (hiss : H.Issued a)
    (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) : a.toNat + metaBytes ≤ Memory.userLimit := by
  have hl' := hl.addFree hiss hnot
  exact hl'.struct_low (by rw [HeapState.addrs_plusFree]
                           exact List.mem_append_right _ (List.mem_singleton_self a))

/-- An unused meta slot lies in a read-write meta area. -/
theorem HeapMem.unused_rw {m : KernelData} (hl : HeapLayout E H) (hmem : HeapMem E m H)
    {a : BitVec 64} (hiss : H.Issued a) (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) :
    Readable m a metaBytes ∧ Writable E.code m a metaBytes := by
  have hl' := hl.addFree hiss hnot
  obtain ⟨r, hr, hk, ⟨h1, h2⟩, -⟩ := hl'.struct_within (a := a) (by
    rw [HeapState.addrs_plusFree]; exact List.mem_append_right _ (List.mem_singleton_self a))
  have hrw := hmem.rw r hr (by rw [hk]; rfl)
  exact ⟨hrw.1.sub h1 h2, hrw.2.sub h1 h2⟩

/-- **A store into an unused meta slot** keeps every field. -/
theorem HeapMem.storeUnused {m : KernelData} (hl : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {a : BitVec 64} (hiss : H.Issued a)
    (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) {x : BitVec 64} {n : Nat} (v : BitVec n)
    (hx1 : a.toNat ≤ x.toNat) (hx2 : x.toNat + n / 8 ≤ a.toNat + metaBytes) :
    HeapMem E (memStore m x v) H := by
  have hlow := hl.unused_low hiss hnot
  refine hmem.frame hinj (KeptBytes.store m x v) fun w hw => ?_
  rw [List.mem_singleton] at hw; subst hw
  exact ⟨by simp only; omega, fun f hf => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
    (show Within (x, n / 8) (a, metaBytes) from ⟨hx1, hx2⟩) (hl.unused_apart hiss hnot hf)⟩


/-! ## The free-meta ring -/

theorem freeHeadAddr_toNat : (ctxAddr + 0x10).toNat = ctxAddr.toNat + 0x10 :=
  toNat_add_small (c := 0x10) (by rw [ctxAddr_toNat]; omega)

/-- With only the free ring changed, a context field is unchanged and apart from
`free_meta_head`, or it is `free_meta_head`. -/
theorem mem_ctxFields_frees {H' : HeapState} (hc : H'.ctx = H.ctx) (ha : H'.areas = H.areas)
    (hr : H'.rings = H.rings) {f : Field} (hf : f ∈ H'.ctxFields) :
    (f ∈ H.ctxFields ∧ NumDisjoint f.range (ctxAddr + 0x10, 8)) ∨
      f = HeapState.ctxField 0x10 8 H'.freeHead := by
  have key : ∀ off w (v : BitVec 64), off + w ≤ 0x3a0 → (off + w ≤ 0x10 ∨ 0x18 ≤ off) →
      NumDisjoint (HeapState.ctxField off w v).range (ctxAddr + 0x10, 8) := by
    intro off w v h1 h2
    simp only [NumDisjoint, HeapState.ctxField, Field.range]
    rw [toNat_add_small (by rw [ctxAddr_toNat]; omega), freeHeadAddr_toNat]
    omega
  have hH : H.ctxFields = [HeapState.ctxField 0x0 8 H'.ctx.secret,
      HeapState.ctxField 0x8 4 (H'.ctx.initDone.setWidth 64), HeapState.ctxField 0x10 8 H.freeHead,
      HeapState.ctxField 0x18 8 H'.ctx.availMeta,
      HeapState.ctxField 0x20 8 (BitVec.ofNat 64 H'.ctx.availMetaCount),
      HeapState.ctxField 0x28 8 (BitVec.ofNat 64 H'.ctx.availMetaAreaCount),
      HeapState.ctxField 0x40 8 H'.tail, HeapState.ctxField 0x48 8 H'.ctx.availMetaAreas] ++
      (List.range 48).map (fun i => HeapState.ctxField (0x50 + 8 * i) 8 (H'.active i)) ++
      [HeapState.ctxField 0x398 8 H'.ctx.brk] := by
    unfold HeapState.ctxFields HeapState.tail HeapState.active; rw [hc, ha, hr]
  unfold HeapState.ctxFields at hf
  rw [List.mem_append, List.mem_append] at hf
  rcases hf with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h
    · left; subst h; refine ⟨by rw [hH]; simp, key _ _ _ (by omega) (by omega)⟩
    · left; subst h; refine ⟨by rw [hH]; simp, key _ _ _ (by omega) (by omega)⟩
    · right; exact h
    all_goals left; subst h; exact ⟨by rw [hH]; simp, key _ _ _ (by omega) (by omega)⟩
  · left
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at hi
    exact ⟨by rw [hH]; exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)), key _ _ _ (by omega) (by omega)⟩
  · left
    rw [List.mem_singleton] at h; subst h
    exact ⟨by rw [hH]; simp, key _ _ _ (by omega) (by omega)⟩

/-- The fields that do not depend on the free ring or the context. -/
def HeapState.coreFields (H : HeapState) : List Field :=
  rodataFields ++ globalFields ++ H.areaFields ++ H.metaFields ++ H.groupFields ++ H.slotFields ++
    H.tailFields

theorem HeapState.coreFields_fields {f : Field} (hf : f ∈ H.coreFields) : f ∈ H.fields := by
  unfold HeapState.coreFields at hf; unfold HeapState.fields
  simp only [List.mem_append] at hf ⊢
  rcases hf with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- A core field is outside every free struct and every listed meta struct. -/
theorem HeapState.coreFields_without {as : List (BitVec 64)} (has : ∀ x ∈ H.metas, x.addr ∉ as)
    {f : Field} (hf : f ∈ H.coreFields) : f ∈ H.fieldsWithout as := by
  unfold HeapState.coreFields at hf; unfold HeapState.fieldsWithout
  have e : H.metas.filter (fun x => decide (x.addr ∉ as)) = H.metas :=
    List.filter_eq_self.2 fun x hx => by simpa using has x hx
  rw [e]
  simp only [List.mem_append] at hf ⊢
  rcases hf with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- A field of `H` with its free ring replaced by `F`: the context's, a core field, or a field of
a member of `F`. -/
theorem mem_fields_setFrees {F : List FreeMeta} {f : Field}
    (hf : f ∈ ({ H with frees := F } : HeapState).fields) :
    f ∈ ({ H with frees := F } : HeapState).ctxFields ∨ f ∈ H.coreFields ∨
      f ∈ F.flatMap HeapState.freeFieldsOf := by
  unfold HeapState.fields at hf; unfold HeapState.coreFields
  simp only [List.mem_append] at hf ⊢
  rcases hf with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inr (Or.inl (Or.inr h))

theorem coreFields_ctx (hl : HeapLayout E H) {f : Field} (hf : f ∈ H.coreFields) :
    NumDisjoint f.range (ctxAddr, ctxSize) :=
  hl.fieldsWithout_ctx (HeapState.coreFields_without (as := []) (fun _ _ => by simp) hf)

/-- **`free_meta` into an empty free ring** (b66): `g->prev = g->next = g` by one 16-byte store,
then `ctx.free_meta_head = g`. -/
theorem HeapMem.freeQueueEmpty {m : KernelData} (hl : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {a : BitVec 64} (hiss : H.Issued a)
    (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) (hfr : H.frees = []) :
    HeapMem E (memStore (memStore m a (pairOf a)) (ctxAddr + 0x10) a) (freeQueue H a) := by
  have hlow := hl.unused_low hiss hnot
  obtain ⟨hrd, hwr⟩ := hmem.unused_rw hl hiss hnot
  have hw16 : Writable E.code m a 16 := hwr.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  have hm1 : HeapMem E (memStore m a (pairOf a)) H :=
    hmem.storeUnused hl hinj hiss hnot (pairOf a) (Nat.le_refl _) (by unfold metaBytes; omega)
  have hinj1 := hinj.of_space (KeptBytes.store m a (pairOf a)).space
  have hk2 := KeptBytes.store (memStore m a (pairOf a)) (ctxAddr + 0x10) a
  have wH : Within (ctxAddr + 0x10, 8) (ctxAddr, ctxSize) := by
    simp only [Within]; rw [freeHeadAddr_toNat]; unfold ctxSize; omega
  have hlowH : (ctxAddr + 0x10).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [freeHeadAddr_toNat, ctxAddr_toNat]; unfold Memory.userLimit; omega
  have kept : ∀ f : Field, f.Holds (memStore m a (pairOf a)) → NumDisjoint f.range (ctxAddr + 0x10, 8) →
      f.Holds (memStore (memStore m a (pairOf a)) (ctxAddr + 0x10) a) :=
    fun f hf h => hf.of_kept hinj1 hk2 fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact ⟨hlowH, h⟩
  have hl' := hl.addFree hiss hnot
  have haF : a ∈ (plusFree H a).metaAddrs ++ (plusFree H a).freeAddrs := by
    rw [HeapState.addrs_plusFree]; exact List.mem_append_right _ (List.mem_singleton_self a)
  have hsc := hl'.struct_ctx haF
  have e8 : (a + 8).toNat = a.toNat + 8 :=
    toNat_add_small (c := 8) (by unfold Memory.userLimit metaBytes at *; omega)
  have hQ : freeQueue H a = { H with frees := [⟨a, a, a⟩] } := by unfold freeQueue; rw [hfr]
  rw [hQ]
  refine ⟨fun f hf => ?_, fun r hr hrw => ?_, ?_⟩
  · rcases mem_fields_setFrees hf with h | h | h
    · rcases mem_ctxFields_frees (H := H) (H' := { H with frees := [⟨a, a, a⟩] }) rfl rfl rfl h
        with ⟨hc, hca⟩ | rfl
      · exact kept f (hm1.fields f (HeapState.ctx_mem_fields hc)) hca
      · refine ⟨Readable.memStore (hm1.ctxRW.1.sub wH.1 wH.2) _ _, ?_⟩
        show memLoad _ (ctxAddr + 0x10) 64 = _
        rw [memLoad_memStore_kernel E.code _ _ (by decide) (by decide) _
          (hm1.ctxRW.2.sub wH.1 wH.2)]
        show a = BitVec.setWidth 64 (([(⟨a, a, a⟩ : FreeMeta)].map (·.addr)).headD 0)
        exact (BitVec.setWidth_eq _).symm
    · exact kept f (hm1.fields f (HeapState.coreFields_fields h)) (NumDisjoint.within
        ⟨Nat.le_refl _, Nat.le_refl _⟩ wH (coreFields_ctx hl h))
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, HeapState.freeFieldsOf,
        List.mem_cons, List.not_mem_nil, or_false] at h
      have hapart : ∀ (x : BitVec 64) (k : Nat), a.toNat ≤ x.toNat → x.toNat + k ≤ a.toNat + 40 →
          NumDisjoint (x, k) (ctxAddr + 0x10, 8) := fun x k h1 h2 =>
        NumDisjoint.within (show Within (x, k) (a, metaBytes) from ⟨h1, by unfold metaBytes; omega⟩)
          wH hsc
      unfold metaBytes at hlow
      rcases h with rfl | rfl
      · refine kept ⟨a, 8, a⟩ ?_ (hapart a 8 (Nat.le_refl _) (by omega))
        show Readable _ a 8 ∧ memLoad _ a 64 = BitVec.setWidth 64 a
        refine ⟨hrd.sub (Nat.le_refl _) (by unfold metaBytes; omega) |>.memStore _ _, ?_⟩
        have := load_store128 (pairOf a) hw16 0 (by decide)
        rw [show a + BitVec.ofNat 64 0 = a by simp] at this
        rw [this]; exact (punpck_lane0 a).trans (BitVec.setWidth_eq _).symm
      · refine kept ⟨a + 8, 8, a⟩ ?_ (hapart (a + 8) 8 (by rw [e8]; omega) (by rw [e8]; omega))
        show Readable _ (a + 8) 8 ∧ memLoad _ (a + 8) 64 = BitVec.setWidth 64 a
        refine ⟨hrd.sub (by rw [e8]; omega) (by rw [e8]; unfold metaBytes; omega) |>.memStore _ _, ?_⟩
        rw [show memLoad (memStore m a (pairOf a)) (a + 8) 64 = (pairOf a).extractLsb' 64 64 from
          load_store128 (pairOf a) hw16 8 (by decide)]
        exact (punpck_lane1 a).trans (BitVec.setWidth_eq _).symm
  · exact ⟨Readable.memStore (Readable.memStore (hmem.rw r hr hrw).1 _ _) _ _,
      Writable.memStore (Writable.memStore (hmem.rw r hr hrw).2 _ _) _ _⟩
  · exact ⟨Readable.memStore (Readable.memStore hmem.ctxRW.1 _ _) _ _,
      Writable.memStore (Writable.memStore hmem.ctxRW.2 _ _) _ _⟩

theorem freeQueue_addrs (H : HeapState) (a : BitVec 64) :
    (freeQueue H a).metaAddrs ++ (freeQueue H a).freeAddrs = (H.metaAddrs ++ H.freeAddrs) ++ [a] := by
  unfold freeQueue
  split
  · next h => unfold HeapState.metaAddrs HeapState.freeAddrs; simp [h]
  · next f fs h =>
    unfold HeapState.metaAddrs HeapState.freeAddrs
    simp only [List.map_append, List.map_map, List.append_assoc, List.map_cons, List.map_nil]
    congr 2
    · rw [h]; apply List.map_congr_left; intro x _
      simp only [Function.comp]
      split <;> split <;> rfl

theorem HeapLayout.queueFree (hl : HeapLayout E H) {a : BitVec 64} (hiss : H.Issued a)
    (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) : HeapLayout E (freeQueue H a) := by
  have hc : (freeQueue H a).ctx = H.ctx ∧ (freeQueue H a).areas = H.areas ∧
      (freeQueue H a).regions = H.regions ∧ (freeQueue H a).groupZoneFields = H.groupZoneFields := by
    unfold freeQueue; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hc, ha, hr, hz⟩ := hc
  have hiss' : ∀ x, H.Issued x → (freeQueue H a).Issued x := by
    intro x hx; unfold HeapState.Issued HeapState.tail at *; rw [hc, ha]; exact hx
  refine ⟨by rw [ha]; exact hl.areaAligned, by rw [ha, hr]; exact hl.areaRegion,
    fun x hx => ?_, ?_, by rw [hr]; exact hl.regionsDisjoint, by rw [hr]; exact hl.regionsLow,
    by rw [hr]; exact hl.regionsForeign, by rw [hr]; exact hl.regionsCtx,
    by rw [hz, hr]; exact hl.groupZone, by rw [hr]; exact hl.staticApart⟩
  · rw [freeQueue_addrs] at hx
    rcases List.mem_append.1 hx with h | h
    · exact hiss' x (hl.issued x h)
    · rw [List.mem_singleton] at h; subst h; exact hiss' _ hiss
  · rw [freeQueue_addrs]
    refine List.nodup_append.2 ⟨hl.metasNodup, by simp, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy
    exact fun h => hnot (h ▸ hx)

/-- **`free_meta` into a non-empty free ring** (b51): `g->next = head; g->prev = head->prev;
tail->next = g; head->prev = g`. -/
theorem HeapMem.freeQueueCons {m : KernelData} (hl : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {a : BitVec 64} (hiss : H.Issued a)
    (hnot : a ∉ H.metaAddrs ++ H.freeAddrs) {f0 : FreeMeta} {fs : List FreeMeta}
    (hfr : H.frees = f0 :: fs) :
    HeapMem E (memStore (memStore (memStore (memStore m (a + 8) f0.addr) a
      (H.freeAddrs.getLastD 0)) (H.freeAddrs.getLastD 0 + 8) a) f0.addr a) (freeQueue H a) := by
  -- names
  have hhdF : f0.addr ∈ H.freeAddrs := by
    unfold HeapState.freeAddrs; rw [hfr]; exact List.mem_cons_self
  have htlF : H.freeAddrs.getLastD 0 ∈ H.freeAddrs := by
    unfold HeapState.freeAddrs; rw [hfr]
    rw [List.getLastD_eq_getLast?]; simp [List.getLast?_eq_some_getLast, List.getLast_mem]
  have hhd : f0.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_right _ hhdF
  have htl : H.freeAddrs.getLastD 0 ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_right _ htlF
  have hl' := hl.addFree hiss hnot
  have haF : a ∈ (plusFree H a).metaAddrs ++ (plusFree H a).freeAddrs := by
    rw [HeapState.addrs_plusFree]; exact List.mem_append_right _ (List.mem_singleton_self a)
  have hsub : ∀ x, x ∈ H.metaAddrs ++ H.freeAddrs →
      x ∈ (plusFree H a).metaAddrs ++ (plusFree H a).freeAddrs := fun x hx => by
    rw [HeapState.addrs_plusFree]; exact List.mem_append_left _ hx
  have hne_ha : f0.addr ≠ a := fun h => hnot (h ▸ hhd)
  have hne_ta : H.freeAddrs.getLastD 0 ≠ a := fun h => hnot (h ▸ htl)
  have dAH := hl'.structs_disjoint haF (hsub _ hhd) (Ne.symm hne_ha)
  have dAT := hl'.structs_disjoint haF (hsub _ htl) (Ne.symm hne_ta)
  have hlowA := hl.unused_low hiss hnot
  have hlowH := hl.struct_low hhd
  have hlowT := hl.struct_low htl
  unfold metaBytes at hlowA hlowH hlowT
  have eA : (a + 8).toNat = a.toNat + 8 := toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
  have eT : (H.freeAddrs.getLastD 0 + 8).toNat = (H.freeAddrs.getLastD 0).toNat + 8 :=
    toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
  obtain ⟨hrdA, hwrA⟩ := hmem.unused_rw hl hiss hnot
  obtain ⟨hrdH, hwrH⟩ := HeapInv.struct_writable hl hmem hhd
  obtain ⟨hrdT, hwrT⟩ := HeapInv.struct_writable hl hmem htl
  -- the four stores
  generalize hT : H.freeAddrs.getLastD 0 = tl at *
  generalize hD : f0.addr = hd at *
  have hk := (((KeptBytes.store m (a + 8) hd).trans (KeptBytes.store _ a tl)).trans
    (KeptBytes.store _ (tl + 8) a)).trans (KeptBytes.store _ hd a)
  have hinj4 := hinj.of_space hk.space
  have keep4 : ∀ f : Field, f.Holds m → NumDisjoint f.range (a, metaBytes) →
      NumDisjoint f.range (tl + 8, 8) → NumDisjoint f.range (hd, 8) →
      f.Holds (memStore (memStore (memStore (memStore m (a + 8) hd) a tl) (tl + 8) a) hd a) :=
    fun f hf h1 h2 h3 => hf.of_kept hinj hk fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with ((rfl | rfl) | rfl) | rfl
      · exact ⟨by simp only; rw [eA]; omega, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
          (show Within (a + 8, 64 / 8) (a, metaBytes) by simp only [Within]; rw [eA]; unfold metaBytes; omega) h1⟩
      · exact ⟨by simp only; omega, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
          (show Within (a, 64 / 8) (a, metaBytes) by simp only [Within]; unfold metaBytes; omega) h1⟩
      · exact ⟨by simp only; rw [eT]; omega, h2⟩
      · exact ⟨by simp only; omega, h3⟩
  -- facts about the stores
  have hk1 := KeptBytes.store m (a + 8) hd
  have hk2 := hk1.trans (KeptBytes.store _ a tl)
  have hk3 := hk2.trans (KeptBytes.store _ (tl + 8) a)
  have lsa : ∀ (mm : KernelData) (x y : BitVec 64) (v : BitVec 64),
      Memory.space mm = Memory.space m → x.toNat + 8 ≤ Memory.userLimit →
      y.toNat + 8 ≤ Memory.userLimit → NumDisjoint (x, 8) (y, 8) →
      memLoad (memStore mm y v) x 64 = memLoad mm x 64 :=
    fun mm x y v hs hx hy hd => ProvableZdr.Llama2c.load_store_apart hinj hs hx hy hd
  have nmeta : ∀ y ∈ H.freeAddrs, ∀ x ∈ H.metas, x.addr ≠ y := by
    intro y hy x hx hxy
    have := (List.nodup_append.1 hl.metasNodup).2.2 x.addr (List.mem_map_of_mem hx) y hy
    exact this hxy
  have apartS : ∀ {y : BitVec 64}, y ∈ H.freeAddrs → ∀ f ∈ H.coreFields,
      NumDisjoint f.range (y, metaBytes) := fun {y} hy f hf =>
    hl.fieldsWithout_apart (List.mem_singleton_self y) (List.mem_append_right _ hy)
      (HeapState.coreFields_without (fun x hx => by
        simp only [List.mem_singleton]; exact nmeta y hy x hx) hf)
  have wT : Within (tl + 8, 8) (tl, metaBytes) := by
    simp only [Within]; rw [eT]; unfold metaBytes; omega
  have wH : Within (hd, 8) (hd, metaBytes) := by simp only [Within]; unfold metaBytes; omega
  have hQ : freeQueue H a = { H with frees := (H.frees.map fun x =>
      let x₁ := if x.addr = tl then { x with next := a } else x
      if x.addr = hd then { x₁ with prev := a } else x₁) ++ [⟨a, tl, hd⟩] } := by
    unfold freeQueue
    split
    · next h => rw [hfr] at h; cases h
    · next f fs' h =>
      rw [hfr] at h; injection h with h1 h2; subst h1
      rw [hT, hD]
  rw [hQ]
  refine ⟨fun f hf => ?_, fun r hr hrw => ?_, ?_⟩
  · rcases mem_fields_setFrees hf with h | h | h
    · have hctx : ∀ f ∈ H.ctxFields,
          f.Holds (memStore (memStore (memStore (memStore m (a + 8) hd) a tl) (tl + 8) a) hd a) :=
        fun f hc => keep4 f (hmem.fields f (HeapState.ctx_mem_fields hc))
          (NumDisjoint.within (ctxField_within hc) ⟨Nat.le_refl _, Nat.le_refl _⟩
            (hl'.struct_ctx haF).symm)
          (NumDisjoint.within (ctxField_within hc) wT (hl.struct_ctx htl).symm)
          (NumDisjoint.within (ctxField_within hc) wH (hl.struct_ctx hhd).symm)
      rcases mem_ctxFields_frees (H := H) (H' := { H with frees := (H.frees.map fun x =>
          let x₁ := if x.addr = tl then { x with next := a } else x
          if x.addr = hd then { x₁ with prev := a } else x₁) ++ [⟨a, tl, hd⟩] }) rfl rfl rfl h
        with ⟨hc, -⟩ | rfl
      · exact hctx f hc
      · have hfh : ({ H with frees := (H.frees.map fun x =>
            let x₁ := if x.addr = tl then { x with next := a } else x
            if x.addr = hd then { x₁ with prev := a } else x₁) ++ [⟨a, tl, hd⟩] } : HeapState).freeHead =
            H.freeHead := by
          unfold HeapState.freeHead HeapState.freeAddrs
          rw [hfr]; simp only [List.map_cons, List.cons_append, List.map_append, List.headD_cons]
          split <;> split <;> rfl
        rw [hfh]
        exact hctx _ (by unfold HeapState.ctxFields; simp)
    · exact keep4 f (hmem.fields f (HeapState.coreFields_fields h))
        (hl.unused_apart hiss hnot (HeapState.coreFields_fields h))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ wT (apartS htlF f h))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ wH (apartS hhdF f h))
    · obtain ⟨x', hx', hfx⟩ := List.mem_flatMap.1 h
      rcases List.mem_append.1 hx' with hx | hx
      · obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hx
        have hxF : x.addr ∈ H.freeAddrs := List.mem_map_of_mem hxm
        have hxA : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_right _ hxF
        have hlowX := hl.struct_low hxA
        unfold metaBytes at hlowX
        have eX : (x.addr + 8).toNat = x.addr.toNat + 8 :=
          toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
        have dXA : NumDisjoint (x.addr, metaBytes) (a, metaBytes) :=
          hl'.structs_disjoint (hsub _ hxA) haF (fun h => hnot (h ▸ hxA))
        have hxp : memLoad m x.addr 64 = x.prev ∧ Readable m x.addr 8 := by
          have := hmem.fields ⟨x.addr, 8, x.prev⟩ (by
            unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
            exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, hxm, by
              simp [HeapState.freeFieldsOf]⟩)))))
          exact ⟨this.2.trans (BitVec.setWidth_eq _), this.1⟩
        have hxn : memLoad m (x.addr + 8) 64 = x.next ∧ Readable m (x.addr + 8) 8 := by
          have := hmem.fields ⟨x.addr + 8, 8, x.next⟩ (by
            unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
            exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, hxm, by
              simp [HeapState.freeFieldsOf]⟩)))))
          exact ⟨this.2.trans (BitVec.setWidth_eq _), this.1⟩
        have hrl : ∀ y : FreeMeta, y.addr = x.addr → (let x₁ := if y.addr = tl then { y with next := a } else y
            if y.addr = hd then { x₁ with prev := a } else x₁).addr = x.addr := by
          intro y hy; split <;> split <;> exact hy
        simp only [HeapState.freeFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hfx
        rcases hfx with rfl | rfl
        · -- the `prev` field
          by_cases hxh : x.addr = hd
          · refine ⟨?_, ?_⟩
            · simp only [hrl x rfl]
              exact Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
                (hxh ▸ hxp.2) _ _) _ _) _ _) _ _
            · simp only [hrl x rfl]
              show memLoad _ x.addr 64 = _
              rw [hxh, memLoad_memStore_kernel E.code _ _ (by decide) (by decide) _
                (Writable.memStore (Writable.memStore (Writable.memStore
                  (hwrH.sub (Nat.le_refl _) (by unfold metaBytes; omega)) _ _) _ _) _ _)]
              simp [hxh]
          · have hpv : (let x₁ := if x.addr = tl then { x with next := a } else x
                if x.addr = hd then { x₁ with prev := a } else x₁).prev = x.prev := by
              simp only [hxh, if_false]; split <;> rfl
            have hold : Field.Holds m ⟨x.addr, 8, x.prev⟩ :=
              ⟨hxp.2, hxp.1.trans (BitVec.setWidth_eq _).symm⟩
            have := keep4 _ hold
              (NumDisjoint.within (show Within (x.addr, 8) (x.addr, metaBytes) by
                simp only [Within]; unfold metaBytes; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ dXA)
              (by
                by_cases hxt : x.addr = tl
                · simp only [NumDisjoint, Field.range]; rw [eT, hxt]; omega
                · exact NumDisjoint.within (show Within (x.addr, 8) (x.addr, metaBytes) by
                    simp only [Within]; unfold metaBytes; omega) wT
                    (hl.structs_disjoint hxA htl hxt))
              (NumDisjoint.within (show Within (x.addr, 8) (x.addr, metaBytes) by
                simp only [Within]; unfold metaBytes; omega) wH (hl.structs_disjoint hxA hhd hxh))
            simp only [hrl x rfl, hpv]; exact this
        · -- the `next` field
          by_cases hxt : x.addr = tl
          · have hnv : (let x₁ := if x.addr = tl then { x with next := a } else x
                if x.addr = hd then { x₁ with prev := a } else x₁).next = a := by
              simp only [hxt, if_true]; split <;> rfl
            refine ⟨?_, ?_⟩
            · simp only [hrl x rfl]
              exact Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
                hxn.2 _ _) _ _) _ _) _ _
            · simp only [hrl x rfl, hnv]
              show memLoad _ (x.addr + 8) 64 = _
              rw [hxt, lsa _ _ _ _ hk3.space (by rw [eT]; omega) (by omega) (by
                  by_cases hht : hd = tl
                  · simp only [NumDisjoint]; rw [eT, hht]; omega
                  · exact NumDisjoint.within wT wH (hl.structs_disjoint htl hhd (Ne.symm hht))),
                memLoad_memStore_kernel E.code _ _ (by decide) (by decide) _
                  (Writable.memStore (Writable.memStore
                    (hwrT.sub (by rw [eT]; omega) (by rw [eT]; unfold metaBytes; omega)) _ _) _ _)]
              exact (BitVec.setWidth_eq _).symm
          · have hnv : (let x₁ := if x.addr = tl then { x with next := a } else x
                if x.addr = hd then { x₁ with prev := a } else x₁).next = x.next := by
              simp only [hxt, if_false]; split <;> rfl
            have hold : Field.Holds m ⟨x.addr + 8, 8, x.next⟩ :=
              ⟨hxn.2, hxn.1.trans (BitVec.setWidth_eq _).symm⟩
            have wX : Within (x.addr + 8, 8) (x.addr, metaBytes) := by
              simp only [Within]; rw [eX]; unfold metaBytes; omega
            have := keep4 _ hold
              (NumDisjoint.within wX ⟨Nat.le_refl _, Nat.le_refl _⟩ dXA)
              (NumDisjoint.within wX wT (hl.structs_disjoint hxA htl hxt))
              (by
                by_cases hxh : x.addr = hd
                · simp only [NumDisjoint, Field.range]; rw [eX, hxh]; omega
                · exact NumDisjoint.within wX wH (hl.structs_disjoint hxA hhd hxh))
            simp only [hrl x rfl, hnv]; exact this
      · rw [List.mem_singleton] at hx; subst hx
        have hm2a : memLoad (memStore (memStore m (a + 8) hd) a tl) a 64 = tl :=
          memLoad_memStore_kernel E.code _ _ (by decide) (by decide) _
            (Writable.memStore (hwrA.sub (Nat.le_refl _) (by unfold metaBytes; omega)) _ _)
        have hm2b : memLoad (memStore (memStore m (a + 8) hd) a tl) (a + 8) 64 = hd := by
          rw [lsa _ _ _ _ hk1.space (by rw [eA]; omega) (by omega)
            (by simp only [NumDisjoint]; rw [eA]; omega)]
          exact memLoad_memStore_kernel E.code _ _ (by decide) (by decide) _
            (hwrA.sub (by rw [eA]; omega) (by rw [eA]; unfold metaBytes; omega))
        have dA8 : ∀ y : BitVec 64, a.toNat ≤ y.toNat → y.toNat + 8 ≤ a.toNat + 40 →
            NumDisjoint (y, 8) (tl + 8, 8) ∧ NumDisjoint (y, 8) (hd, 8) := fun y h1 h2 =>
          ⟨NumDisjoint.within (show Within (y, 8) (a, metaBytes) from ⟨h1, by unfold metaBytes; omega⟩)
            wT dAT, NumDisjoint.within (show Within (y, 8) (a, metaBytes) from
            ⟨h1, by unfold metaBytes; omega⟩) wH dAH⟩
        simp only [HeapState.freeFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hfx
        rcases hfx with rfl | rfl
        · obtain ⟨d1, d2⟩ := dA8 a (Nat.le_refl _) (by omega)
          show Readable _ a 8 ∧ memLoad _ a 64 = _
          refine ⟨Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
            (hrdA.sub (Nat.le_refl _) (by unfold metaBytes; omega)) _ _) _ _) _ _) _ _, ?_⟩
          rw [lsa _ _ _ _ hk3.space (by omega) (by omega) d2,
            lsa _ _ _ _ hk2.space (by omega) (by rw [eT]; omega) d1, hm2a]
          exact (BitVec.setWidth_eq _).symm
        · obtain ⟨d1, d2⟩ := dA8 (a + 8) (by rw [eA]; omega) (by rw [eA]; omega)
          show Readable _ (a + 8) 8 ∧ memLoad _ (a + 8) 64 = _
          refine ⟨Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
            (hrdA.sub (by rw [eA]; omega) (by rw [eA]; unfold metaBytes; omega)) _ _) _ _) _ _) _ _, ?_⟩
          rw [lsa _ _ _ _ hk3.space (by rw [eA]; omega) (by omega) d2,
            lsa _ _ _ _ hk2.space (by rw [eA]; omega) (by rw [eT]; omega) d1, hm2b]
          exact (BitVec.setWidth_eq _).symm
  · exact ⟨hk.readable (hmem.rw r hr hrw).1, hk.writable (hmem.rw r hr hrw).2⟩
  · exact ⟨hk.readable hmem.ctxRW.1, hk.writable hmem.ctxRW.2⟩

/-! ## `unring` and the nested group's back-pointer -/

theorem Within.trans {x r s : Range} (h₁ : Within x r) (h₂ : Within r s) : Within x s :=
  ⟨Nat.le_trans h₂.1 h₁.1, Nat.le_trans h₁.2 h₂.2⟩

/-- `unring` maps the metas by a shape-preserving function and replaces one ring. -/
theorem unring_eq (H : HeapState) (g : Meta) :
    ∃ Φ : Meta → Meta, (∀ x, SameShape x (Φ x)) ∧ ∃ sc r,
      unring H g = (H.setRing sc r).updMetas Φ ∨ unring H g = H := by
  unfold unring
  split
  · split
    · refine ⟨activateMeta ((dequeueState H g).active g.sc) ∘ dequeueMeta g,
        fun x => (dequeueMeta_shape g x).trans (activateMeta_shape _ _), g.sc,
        (H.rings g.sc).erase g.addr, Or.inl ?_⟩
      unfold dequeueState; rw [updMetas_updMetas]
    · exact ⟨dequeueMeta g, dequeueMeta_shape g, g.sc, (H.rings g.sc).erase g.addr, Or.inl rfl⟩
  · exact ⟨id, fun x => SameShape.refl x, 0, [], Or.inr rfl⟩

theorem HeapLayout.unringed (hl : HeapLayout E H) (g : Meta) : HeapLayout E (unring H g) := by
  obtain ⟨Φ, hΦ, sc, r, h | h⟩ := unring_eq H g <;> rw [h]
  · exact (hl.setRing sc r).updMetas hΦ
  · exact hl

theorem HeapState.groupZone_unring (H : HeapState) (g : Meta) :
    (unring H g).groupZoneFields = H.groupZoneFields := by
  obtain ⟨Φ, hΦ, sc, r, h | h⟩ := unring_eq H g <;> rw [h]
  · rw [HeapLayout.groupZone_updMetas hΦ]; rfl

theorem HeapState.regions_unring (H : HeapState) (g : Meta) : (unring H g).regions = H.regions := by
  obtain ⟨Φ, hΦ, sc, r, h | h⟩ := unring_eq H g <;> rw [h] <;> rfl

theorem HeapState.areas_unring (H : HeapState) (g : Meta) : (unring H g).areas = H.areas := by
  obtain ⟨Φ, hΦ, sc, r, h | h⟩ := unring_eq H g <;> rw [h] <;> rfl

theorem HeapState.metaAddrs_unring (H : HeapState) (g : Meta) :
    (unring H g).metaAddrs = H.metaAddrs := by
  obtain ⟨Φ, hΦ, sc, r, h | h⟩ := unring_eq H g <;> rw [h]
  · exact HeapLayout.metaAddrs_updMetas hΦ

theorem HeapState.frees_unring (H : HeapState) (g : Meta) : (unring H g).frees = H.frees := by
  obtain ⟨Φ, hΦ, sc, r, h | h⟩ := unring_eq H g <;> rw [h] <;> rfl

/-- **`g->mem->meta = 0`** (b64, `free_group` of a nested group): once `g` is released, every
field is apart from its group's back-pointer (`headerExcl`, and the regions for the rest). -/
theorem HeapMem.headerStore {m : KernelData} (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
    (hmem : HeapMem E m (dropMeta (unring H g) g)) (hinj : AllInjective m) (v : BitVec 64) :
    HeapMem E (memStore m g.group v) (dropMeta (unring H g) g) := by
  have hl := hwf.layout
  have hl1 := (hl.unringed g).dropped g
  -- g's back-pointer lies in a group region
  have hgf : (⟨g.group, 8, g.addr⟩ : Field) ∈ H.groupZoneFields := by
    unfold HeapState.groupZoneFields HeapState.groupFields
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, by
      simp [HeapState.groupFieldsOf]⟩))
  obtain ⟨rg, hrg, ⟨o, hko⟩, hg1, hg2⟩ := hl.groupZone _ hgf
  have wG : Within (g.group, 8) rg.range := ⟨hg1, hg2⟩
  have hlowG : g.group.toNat + 8 ≤ Memory.userLimit := by
    have := hl.regionsLow rg hrg; simp only [Region.range] at wG; exact Nat.le_trans wG.2 this
  have apartF : ∀ f ∈ (dropMeta (unring H g) g).fields, NumDisjoint f.range (g.group, 8) := by
    intro f hf
    rcases HeapState.fields_cases hf with h | h
    · exact NumDisjoint.within (ctxField_within h) wG (hl.regionsCtx rg hrg).symm
    · unfold HeapState.fieldsWithout at h
      simp only [List.mem_append] at h
      rcases h with ((((((hs | hs) | har) | hme) | hfr) | hgz) | hsl) | ht
      · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ wG
          (hl.staticApart rg hrg f (List.mem_append_left _ hs)).symm
      · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ wG
          (hl.staticApart rg hrg f (List.mem_append_right _ hs)).symm
      · -- an area's check word: in the area's region, a different region from the group's
        unfold HeapState.areaFields dropMeta at har
        rw [HeapState.areas_unring] at har
        obtain ⟨A, hA, rfl⟩ := List.mem_map.1 har
        obtain ⟨prov, hreg⟩ := hl.areaRegion A hA
        have hne : (⟨A, 4096, prov, .metaArea⟩ : Region) ≠ rg := by
          intro h; rw [← h] at hko; cases hko
        exact NumDisjoint.within (show Within (A, 8) (Region.range ⟨A, 4096, prov, .metaArea⟩) by
          simp only [Within, Region.range]; omega) wG (hl.regions_disjoint hreg hrg hne)
      · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
        have hx' : x.addr ∈ H.metaAddrs ++ H.freeAddrs := by
          have : x ∈ (unring H g).metas := (List.mem_filter.1 (List.mem_filter.1 hx).1).1
          have := List.mem_map_of_mem (f := Meta.addr) this
          rw [show (unring H g).metas.map Meta.addr = (unring H g).metaAddrs from rfl,
            HeapState.metaAddrs_unring] at this
          exact List.mem_append_left _ this
        obtain ⟨r, hr, hk, hw, -⟩ := hl.struct_within hx'
        have hne : r ≠ rg := by intro h; rw [h] at hk; rw [hk] at hko; cases hko
        have hfx' : Within f.range (x.addr, metaBytes) :=
          metaField_within (hl.struct_low hx') hfx
        exact NumDisjoint.within (Within.trans hfx' hw) wG
          (hl.regions_disjoint hr hrg hne)
      · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
        have hxF : x ∈ H.frees := by
          have := (List.mem_filter.1 hx).1
          unfold dropMeta at this; rwa [HeapState.frees_unring] at this
        have hx' : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
          List.mem_append_right _ (List.mem_map_of_mem hxF)
        obtain ⟨r, hr, hk, hw, -⟩ := hl.struct_within hx'
        have hne : r ≠ rg := by intro h; rw [h] at hk; rw [hk] at hko; cases hko
        exact NumDisjoint.within (Within.trans (freeField_within (hl.struct_low hx') hfx) hw)
          wG (hl.regions_disjoint hr hrg hne)
      all_goals
        have hz : f ∈ (dropMeta (unring H g) g).groupZoneFields := by
          unfold HeapState.groupZoneFields; simp only [List.mem_append]
          first
          | exact Or.inl (Or.inl hgz)
          | exact Or.inl (Or.inr hsl)
          | exact Or.inr ht
        have hzH : f ∈ H.groupZoneFields := by
          rw [← HeapState.groupZone_unring H g]; exact HeapState.groupZone_dropMeta_sub hz
        have hne : f ≠ ⟨g.group, 8, g.addr⟩ := by
          intro hfe; subst hfe
          first
          | (obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hgz
             have hxg : x.addr ≠ g.addr := by
               have := (List.mem_filter.1 hx).2; simpa using this
             unfold HeapState.groupFieldsOf at hfx
             simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
               List.not_mem_nil, or_false] at hfx
             rcases hfx with (h | h) | ⟨i, -, h⟩
             · injection h with h1 h2 h3; exact hxg h3.symm
             · injection h with h1 h2; cases h2
             · injection h with h1 h2; cases h2)
          | (obtain ⟨x, -, hfx⟩ := List.mem_flatMap.1 hsl
             unfold HeapState.slotFieldsOf at hfx
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx
             rcases hfx with h | h | h <;> (injection h with h1 h2; cases h2))
          | (obtain ⟨x, -, hfx⟩ := List.mem_flatMap.1 ht
             obtain ⟨sl, -, hfs⟩ := List.mem_flatMap.1 hfx
             unfold HeapState.tailFieldsOf at hfs
             split at hfs
             · simp only [List.mem_append] at hfs
               rcases hfs with h | h
               · split at h
                 · cases h
                 · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                   injection h with h1 h2; cases h2
               · split at h
                 · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                   rcases h with h | h <;> (injection h with h1 h2; cases h2)
                 · cases h
             · cases hfs)
        have hfH : f ∈ H.fields := by
          unfold HeapState.groupZoneFields at hzH; unfold HeapState.fields
          simp only [List.mem_append] at hzH ⊢
          rcases hzH with (h | h) | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        rcases hwf.headerExcl g hg f hfH with h | h
        · exact absurd h hne
        · exact h
  refine hmem.frame hinj (KeptBytes.store m g.group v) fun w hw => ?_
  rw [List.mem_singleton] at hw; subst hw
  exact ⟨hlowG, apartF⟩

/-! ## The unpinned context counters -/

/-- The context's bytes from `0x1d0` to `0x398` (`usage_by_class`, `unmap_seq`, `bounces`, `seq`)
hold no field. -/
theorem ctxScratch_apart (hwf : HeapLayout E H) {off w : Nat} (h1 : 0x1d0 ≤ off)
    (h2 : off + w ≤ 0x398) {f : Field} (hf : f ∈ H.fields) :
    NumDisjoint f.range (ctxAddr + BitVec.ofNat 64 off, w) := by
  have ea : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [ctxAddr_toNat]; omega)
  rcases HeapState.fields_cases hf with h | h
  · unfold HeapState.ctxFields at h
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
      or_false] at h
    have key : ∀ o wd (v : BitVec 64), o + wd ≤ 0x3a0 → (o + wd ≤ off ∨ off + w ≤ o) →
        NumDisjoint (HeapState.ctxField o wd v).range (ctxAddr + BitVec.ofNat 64 off, w) := by
      intro o wd v ho hd
      have eo : (ctxAddr + BitVec.ofNat 64 o).toNat = ctxAddr.toNat + o :=
        toNat_add_small (by rw [ctxAddr_toNat]; omega)
      simp only [NumDisjoint, HeapState.ctxField, Field.range]
      rw [eo, ea]; omega
    rcases h with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h
    all_goals first
      | (subst h; exact key _ _ _ (by decide) (by omega))
      | exact key _ _ _ (by omega) (by omega)
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
      (show Within (ctxAddr + BitVec.ofNat 64 off, w) (ctxAddr, ctxSize) by
        simp only [Within]; rw [ea]; unfold ctxSize; omega) (hwf.fieldsWithout_ctx h)

/-- **A store into the context's counters** keeps every field. -/
theorem HeapMem.ctxScratch {m : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {off : Nat} (h1 : 0x1d0 ≤ off) {n : Nat} (h2 : off + n / 8 ≤ 0x398)
    (v : BitVec n) : HeapMem E (memStore m (ctxAddr + BitVec.ofNat 64 off) v) H := by
  refine hmem.frame hinj (KeptBytes.store m _ v) fun w hw => ?_
  rw [List.mem_singleton] at hw; subst hw
  have ea : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [ctxAddr_toNat]; omega)
  exact ⟨by simp only; rw [ea, ctxAddr_toNat]; unfold Memory.userLimit; omega,
    fun f hf => ctxScratch_apart hwf h1 h2 hf⟩

end ProvableZdr.Mallocng
