import ProvableZdr.Mallocng.Layout

/-!
# Abstract heap updates and the model of `nontrivial_free`

The heap functions change the abstract heap by a few operations: update one meta's links or
masks (`mapMeta`, keeping its shape: address, group, word, `active_idx` byte), change an active
ring (`setRing`), and so on. `fields_*` lemmas say which fields such an update changes, so a
machine proof carries every other field across its stores (`Layout.lean`).

`NtfRel H g idx H' mi`: the outcomes of `nontrivial_free(g, idx)` on the abstract heap, with
the `mapinfo` it returns. The release of a fully free group is added with the free path's proof.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

/-- `1u << idx`, the slot's bit. -/
def selfMask (idx : Nat) : BitVec 32 := 1 <<< idx

/-- `(2u << last_idx) - 1`, as the code computes it (32-bit). -/
def allMask32 (g : Meta) : BitVec 32 := 2 <<< g.lastIdx - 1

/-- For an occupied singleton, freeing its only index completes the whole
group. The bounds on both masks and the two clear bits suffice. -/
theorem singleton_allFreed {g : Meta} {i : Nat} (masks : g.MasksOk) (one : g.lastIdx = 0)
    (idx : i ≤ g.lastIdx) (av : g.avail.getLsbD i = false) (fr : g.freed.getLsbD i = false) :
    selfMask i + (g.freed ||| g.avail) = allMask32 g := by
  obtain rfl : i = 0 := by omega
  have clear (v : BitVec 32) (bounded : v.toNat &&& g.allMask = v.toNat)
      (bit : v.getLsbD 0 = false) : v = 0 := by
    have limit : g.allMask = 1 := by simp [Meta.allMask, one]
    rw [limit] at bounded
    have vlt : v.toNat < 2 := by
      rw [← bounded]
      change v.toNat &&& (2 ^ 1 - 1) < 2 ^ 1
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    by_cases z : v.toNat = 0
    · exact BitVec.eq_of_toNat_eq z
    · have eq : v = 1 := BitVec.eq_of_toNat_eq (show v.toNat = 1 by omega)
      rw [eq] at bit
      contradiction
  rw [clear g.freed masks.freedIn fr, clear g.avail masks.availIn av, allMask32, one]
  decide

/-- The non-final-slot branch of free always leaves the nominal stride
available to subsequent allocations of the same size class. -/
theorem retainStride_of_nonlast {g : Meta} {i : Nat} (masks : g.MasksOk)
    (idx : i ≤ g.lastIdx) (av : g.avail.getLsbD i = false) (fr : g.freed.getLsbD i = false)
    (other : selfMask i + (g.freed ||| g.avail) ≠ allMask32 g) :
    16 * sizeClass g.sc ≤ g.stride := by
  have nonzero : g.lastIdx ≠ 0 := fun one => other (singleton_allFreed masks one idx av fr)
  simp [Meta.stride, nonzero]


/-- The two metas differ at most in their links and masks. -/
structure SameShape (g g' : Meta) : Prop where
  addr : g'.addr = g.addr
  group : g'.group = g.group
  word : g'.word = g.word
  activeByte : g'.activeByte = g.activeByte

theorem SameShape.refl (g : Meta) : SameShape g g := ⟨rfl, rfl, rfl, rfl⟩

theorem SameShape.stride {g g' : Meta} (h : SameShape g g') : g'.stride = g.stride := by
  unfold Meta.stride Meta.lastIdx Meta.maplen Meta.sc; rw [h.word]

theorem SameShape.slotStart {g g' : Meta} (h : SameShape g g') (i : Nat) :
    g'.slotStart i = g.slotStart i := by
  unfold Meta.slotStart Meta.storage; rw [h.stride, h.group]

theorem SameShape.lastIdx {g g' : Meta} (h : SameShape g g') : g'.lastIdx = g.lastIdx := by
  unfold Meta.lastIdx; rw [h.word]

theorem SameShape.sc {g g' : Meta} (h : SameShape g g') : g'.sc = g.sc := by
  unfold Meta.sc; rw [h.word]

theorem SameShape.groupFieldsOf {g g' : Meta} (h : SameShape g g') :
    HeapState.groupFieldsOf g' = HeapState.groupFieldsOf g := by
  unfold HeapState.groupFieldsOf
  rw [h.addr, h.group, h.activeByte, h.lastIdx]
  congr 1
  exact List.map_congr_left fun i _ => by rw [h.slotStart]

theorem SameShape.tailFieldsOf {g g' : Meta} (h : SameShape g g') (s : Slot) :
    HeapState.tailFieldsOf g' s = HeapState.tailFieldsOf g s := by
  unfold HeapState.tailFieldsOf HeapState.reservedOf HeapState.slotEnd
  rw [h.slotStart, h.stride]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

namespace HeapState

/-- Update the meta at `a` by `φ`. -/
def mapMeta (H : HeapState) (a : BitVec 64) (φ : Meta → Meta) : HeapState :=
  { H with metas := H.metas.map fun x => if x.addr = a then φ x else x }

/-- Replace `ctx.active[sc]`'s ring. -/
def setRing (H : HeapState) (sc : Nat) (r : List (BitVec 64)) : HeapState :=
  { H with rings := fun i => if i = sc then r else H.rings i }

/-- Every field but the context's and the struct fields of the objects at `as`: the fields a
store into those structs (or into context words) cannot touch. -/
def fieldsWithout (H : HeapState) (as : List (BitVec 64)) : List Field :=
  rodataFields ++ globalFields ++ H.areaFields ++
    (H.metas.filter (·.addr ∉ as)).flatMap metaFieldsOf ++
    (H.frees.filter (·.addr ∉ as)).flatMap freeFieldsOf ++
    H.groupFields ++ H.slotFields ++ H.tailFields

theorem fieldsWithout_sub {H : HeapState} {as : List (BitVec 64)} {f : Field}
    (hf : f ∈ H.fieldsWithout as) : f ∈ H.fields := by
  unfold fieldsWithout at hf
  unfold fields
  simp only [List.mem_append] at hf ⊢
  rcases hf with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
    obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.1 h
    exact List.mem_flatMap.2 ⟨g, (List.mem_filter.1 hg).1, hfg⟩
  · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    exact List.mem_flatMap.2 ⟨x, (List.mem_filter.1 hx).1, hfx⟩
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- Update every meta by `Φ`. -/
def updMetas (H : HeapState) (Φ : Meta → Meta) : HeapState :=
  { H with metas := H.metas.map Φ }

theorem ctxFields_updMetas (H : HeapState) (Φ : Meta → Meta) :
    (H.updMetas Φ).ctxFields = H.ctxFields := rfl

theorem groupFields_updMetas {H : HeapState} {Φ : Meta → Meta} (hΦ : ∀ x, SameShape x (Φ x)) :
    (H.updMetas Φ).groupFields = H.groupFields := by
  unfold groupFields updMetas
  rw [List.flatMap_map]
  exact flatMap_congr' fun x _ => (hΦ x).groupFieldsOf

theorem tailFields_updMetas {H : HeapState} {Φ : Meta → Meta} (hΦ : ∀ x, SameShape x (Φ x)) :
    (H.updMetas Φ).tailFields = H.tailFields := by
  unfold tailFields updMetas slotsOf
  rw [List.flatMap_map]
  refine flatMap_congr' fun x _ => ?_
  rw [(hΦ x).addr]
  exact flatMap_congr' fun s _ => (hΦ x).tailFieldsOf s

/-- **The fields after updating the metas at `as`** (links and masks only): untouched fields,
context fields, or the updated metas' own fields. -/
theorem mem_fields_updMetas {H : HeapState} {Φ : Meta → Meta} {as : List (BitVec 64)}
    (hΦ : ∀ x, SameShape x (Φ x)) (hid : ∀ x, x.addr ∉ as → Φ x = x)
    (hfree : ∀ x ∈ H.frees, x.addr ∉ as) {f : Field}
    (hf : f ∈ (H.updMetas Φ).fields) :
    f ∈ H.fieldsWithout as ∨ f ∈ H.ctxFields ∨
      ∃ x ∈ H.metas, x.addr ∈ as ∧ f ∈ metaFieldsOf (Φ x) := by
  unfold fields at hf
  rw [ctxFields_updMetas, groupFields_updMetas hΦ, tailFields_updMetas hΦ] at hf
  unfold fieldsWithout
  simp only [List.mem_append] at hf ⊢
  rcases hf with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · unfold metaFields updMetas at h
    rw [List.flatMap_map] at h
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    by_cases hxa : x.addr ∈ as
    · exact Or.inr (Or.inr ⟨x, hx, hxa, hfx⟩)
    · rw [hid x hxa] at hfx
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true hxa⟩, hfx⟩))))))
  · unfold freeMetaFields at h
    obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 h
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true (hfree x hx)⟩, hfx⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)

/-- The context fields after replacing ring `sc`: unchanged but for `active[sc]`. -/
theorem mem_ctxFields_setRing {H : HeapState} {sc : Nat} {r : List (BitVec 64)} {f : Field}
    (hf : f ∈ (H.setRing sc r).ctxFields) :
    f ∈ H.ctxFields ∨ f = ctxField (0x50 + 8 * sc) 8 (r.headD 0) := by
  unfold ctxFields at hf ⊢
  simp only [List.mem_append, List.mem_map, List.mem_range] at hf ⊢
  rcases hf with (h | ⟨i, hi, rfl⟩) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · by_cases his : i = sc
    · subst his; right; simp [active, setRing]
    · left; left; right; exact ⟨i, hi, by simp [active, setRing, his]⟩
  · exact Or.inl (Or.inr h)

theorem fields_setRing (H : HeapState) (sc : Nat) (r : List (BitVec 64)) :
    (H.setRing sc r).fields = rodataFields ++ globalFields ++ (H.setRing sc r).ctxFields ++
      H.areaFields ++ H.metaFields ++ H.freeMetaFields ++ H.groupFields ++ H.slotFields ++
      H.tailFields := rfl

end HeapState

theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: l, h, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · exact hx'.trans hy'.symm
    · subst hx'; exact absurd (he ▸ List.mem_map_of_mem hy') h.1
    · subst hy'; exact absurd (he.symm ▸ List.mem_map_of_mem hx') h.1
    · exact inj_of_nodup_map h.2 hx' hy' he

namespace HeapLayout

variable {E : HeapEnv} {H : HeapState}

/-- Every field outside the context and the structs at `as` is apart from each such struct. -/
theorem fieldsWithout_apart (hwf : HeapLayout E H) {as : List (BitVec 64)} {a : BitVec 64}
    (haas : a ∈ as) (ha : a ∈ H.metaAddrs ++ H.freeAddrs) {f : Field}
    (hf : f ∈ H.fieldsWithout as) : NumDisjoint f.range (a, metaBytes) := by
  unfold HeapState.fieldsWithout at hf
  simp only [List.mem_append] at hf
  rcases hf with ((((((hs | hs) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact hwf.struct_static ha (List.mem_append_left _ hs)
  · exact hwf.struct_static ha (List.mem_append_right _ hs)
  · unfold HeapState.areaFields at har
    obtain ⟨A', hA', rfl⟩ := List.mem_map.1 har
    exact hwf.struct_area ha hA'
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
    obtain ⟨hxm, hxa⟩ := List.mem_filter.1 hx
    have hxa' : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem hxm)
    have hne : x.addr ≠ a := fun h => by
      simp only [decide_eq_true_eq] at hxa; exact hxa (h ▸ haas)
    exact NumDisjoint.within (metaField_within (hwf.struct_low hxa') hfx)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.structs_disjoint hxa' ha hne)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
    obtain ⟨hxm, hxa⟩ := List.mem_filter.1 hx
    have hxa' : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem hxm)
    have hne : x.addr ≠ a := fun h => by
      simp only [decide_eq_true_eq] at hxa; exact hxa (h ▸ haas)
    exact NumDisjoint.within (freeField_within (hwf.struct_low hxa') hfx)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.structs_disjoint hxa' ha hne)
  · exact hwf.struct_groupZone ha (List.mem_append_left _ (List.mem_append_left _ hg))
  · exact hwf.struct_groupZone ha (List.mem_append_left _ (List.mem_append_right _ hsl))
  · exact hwf.struct_groupZone ha (List.mem_append_right _ ht)

/-- A meta in use is not a free meta. -/
theorem meta_not_free (hwf : HeapLayout E H) {g : Meta} (hg : g ∈ H.metas) :
    ∀ x ∈ H.frees, x.addr ∉ [g.addr] := by
  intro x hx hxa
  rw [List.mem_singleton] at hxa
  have hnd := hwf.metasNodup
  rw [List.nodup_append] at hnd
  exact hnd.2.2 _ (List.mem_map_of_mem hg) _ (List.mem_map_of_mem hx) hxa.symm

/-- Two metas in use at one address are one. -/
theorem meta_unique (hwf : HeapLayout E H) {g x : Meta} (hg : g ∈ H.metas) (hx : x ∈ H.metas)
    (h : x.addr = g.addr) : x = g := by
  have hnd := (List.nodup_append.1 hwf.metasNodup).1
  exact inj_of_nodup_map hnd hx hg h

end HeapLayout

namespace HeapLayout

variable {E : HeapEnv} {H : HeapState}

theorem metaAddrs_updMetas {Φ : Meta → Meta} (hΦ : ∀ x, SameShape x (Φ x)) :
    (H.updMetas Φ).metaAddrs = H.metaAddrs := by
  unfold HeapState.metaAddrs HeapState.updMetas
  rw [List.map_map]
  exact List.map_congr_left fun x _ => (hΦ x).addr

theorem groupZone_updMetas {Φ : Meta → Meta} (hΦ : ∀ x, SameShape x (Φ x)) :
    (H.updMetas Φ).groupZoneFields = H.groupZoneFields := by
  unfold HeapState.groupZoneFields
  rw [HeapState.groupFields_updMetas hΦ, HeapState.tailFields_updMetas hΦ]; rfl

/-- Updating links and masks keeps the layout. -/
theorem updMetas (hl : HeapLayout E H) {Φ : Meta → Meta} (hΦ : ∀ x, SameShape x (Φ x)) :
    HeapLayout E (H.updMetas Φ) :=
  { areaAligned := hl.areaAligned, areaRegion := hl.areaRegion
    issued := by rw [metaAddrs_updMetas hΦ]; exact hl.issued
    metasNodup := by rw [metaAddrs_updMetas hΦ]; exact hl.metasNodup
    regionsDisjoint := hl.regionsDisjoint, regionsLow := hl.regionsLow
    regionsForeign := hl.regionsForeign, regionsCtx := hl.regionsCtx
    groupZone := by rw [groupZone_updMetas hΦ]; exact hl.groupZone
    staticApart := hl.staticApart }

/-- Replacing an active ring keeps the layout. -/
theorem setRing (hl : HeapLayout E H) (sc : Nat) (r : List (BitVec 64)) :
    HeapLayout E (H.setRing sc r) :=
  ⟨hl.areaAligned, hl.areaRegion, hl.issued, hl.metasNodup, hl.regionsDisjoint, hl.regionsLow,
    hl.regionsForeign, hl.regionsCtx, hl.groupZone, hl.staticApart⟩

end HeapLayout

/-- `a_or(&g->freed_mask, self)`. -/
def orMeta (g : Meta) (idx : Nat) (x : Meta) : Meta :=
  if x.addr = g.addr then { x with freed := x.freed ||| selfMask idx } else x

/-- `queue(&ctx.active[sc], g)`: `g` goes between the ring's tail and head (the ring `[g]` when it
was empty: `head = tail = g`). -/
def queueMeta (g : Meta) (head tail : BitVec 64) (x : Meta) : Meta :=
  let x₁ := if x.addr = g.addr then { x with prev := tail, next := head } else x
  let x₂ := if x.addr = head then { x₁ with prev := g.addr } else x₁
  if x.addr = tail then { x₂ with next := g.addr } else x₂

theorem orMeta_shape (g : Meta) (idx : Nat) (x : Meta) : SameShape x (orMeta g idx x) := by
  unfold orMeta; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem queueMeta_shape (g : Meta) (head tail : BitVec 64) (x : Meta) :
    SameShape x (queueMeta g head tail x) := by
  unfold queueMeta; dsimp only
  split <;> split <;> split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The heap after `queue(&ctx.active[g->sizeclass], g)`. -/
def queueState (H : HeapState) (g : Meta) : HeapState :=
  (H.setRing g.sc (H.rings g.sc ++ [g.addr])).updMetas
    (queueMeta g ((H.rings g.sc).headD g.addr) ((H.rings g.sc).getLastD g.addr))

theorem mem_ringed {H : HeapState} {a : BitVec 64} {sc : Nat} (hsc : sc < 48) (h : a ∈ H.rings sc) :
    a ∈ H.ringed :=
  List.mem_flatMap.2 ⟨sc, List.mem_range.2 hsc, h⟩

/-- A meta's address is not 0 (it lies in an area, above its header). -/
theorem HeapLayout.meta_ne_zero {E : HeapEnv} {H : HeapState} (hl : HeapLayout E H) {a : BitVec 64}
    (ha : a ∈ H.metaAddrs ++ H.freeAddrs) : a ≠ 0 := by
  obtain ⟨A, -, k, -, -, -, -, hv, -⟩ := hl.issued_within ha
  intro h; rw [h] at hv; simp only [areaHeader] at hv; simp at hv; omega

/-! ### Releasing a group (`free_group`, `free_meta`) -/

/-- `dequeue(&ctx.active[sc], g)` on the metas: `g`'s ring neighbours are linked to each other
and `g`'s links cleared. In a ring of one, `g.prev = g.next = g` and only `g` changes. -/
def dequeueMeta (g : Meta) (x : Meta) : Meta :=
  if x.addr = g.addr then { x with prev := 0, next := 0 } else
    let x₁ := if x.addr = g.prev then { x with next := g.next } else x
    if x.addr = g.next then { x₁ with prev := g.prev } else x₁

theorem dequeueMeta_shape (g : Meta) (x : Meta) : SameShape x (dequeueMeta g x) := by
  unfold dequeueMeta; dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The heap after `dequeue(&ctx.active[g->sizeclass], g)`. -/
def dequeueState (H : HeapState) (g : Meta) : HeapState :=
  (H.setRing g.sc ((H.rings g.sc).erase g.addr)).updMetas (dequeueMeta g)

/-- `activate_group`'s mask of activated slots, `(2u << active_idx) - 1`. -/
def actMask (x : Meta) : BitVec 32 := 2 <<< x.activeIdx - 1

/-- `activate_group(m)` for the meta at `a`: its activated freed slots become available. -/
def activateMeta (a : BitVec 64) (x : Meta) : Meta :=
  if x.addr = a then { x with avail := x.freed &&& actMask x, freed := x.freed &&& ~~~(actMask x) }
  else x

theorem activateMeta_shape (a : BitVec 64) (x : Meta) : SameShape x (activateMeta a x) := by
  unfold activateMeta; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem Meta.ReuseSafe.of_masks {x y : Meta} (old : x.ReuseSafe) (shape : SameShape x y)
    (a : y.avail = x.avail) (f : y.freed = x.freed) : y.ReuseSafe :=
  old.transport shape.word fun az fz => ⟨a.trans az, f.trans fz⟩

theorem Meta.ReuseSafe.of_activation {x y : Meta} (old : x.ReuseSafe) (shape : SameShape x y)
    (a : y.avail = x.freed &&& actMask x) (f : y.freed = x.freed &&& ~~~(actMask x)) :
    y.ReuseSafe := by
  apply old.transport shape.word
  intro _ fz
  rw [a, f, fz]
  exact ⟨BitVec.zero_and, BitVec.zero_and⟩

/-- All previously unavailable slots stay unavailable when a subset of the
available mask is written. -/
theorem Meta.ReuseSafe.of_subset {x y : Meta} (old : x.ReuseSafe) (word : y.word = x.word)
    (sub : y.avail &&& x.avail = y.avail) (freed : y.freed = x.freed) : y.ReuseSafe := by
  apply old.transport word
  intro a f
  rw [a] at sub
  exact ⟨sub.symm.trans BitVec.and_zero, freed.trans f⟩

theorem activateMeta_reuseSafe (a) (x : Meta) (safe : x.ReuseSafe) : (activateMeta a x).ReuseSafe := by
  by_cases hit : x.addr = a
  · apply safe.of_activation (activateMeta_shape a x)
    · simp only [activateMeta, hit, ite_true]
    · simp only [activateMeta, hit, ite_true]
  · simpa only [activateMeta, ite_eq_right hit] using safe

/-- `g` leaves its ring (`if (g->next) { … }` in `nontrivial_free`): dequeued, and if it headed a
ring that is still not empty, the new head is activated. Off every ring, nothing changes. -/
def unring (H : HeapState) (g : Meta) : HeapState :=
  if g.addr ∈ H.rings g.sc then
    if H.active g.sc = g.addr ∧ (dequeueState H g).active g.sc ≠ 0 then
      (dequeueState H g).updMetas (activateMeta ((dequeueState H g).active g.sc))
    else dequeueState H g
  else H

/-- `free_group(g)`'s release: `g` leaves the metas in use, and the slot holding it (if it is
nested) is no longer occupied. Its mapping (if it has one) stays a region until `free` unmaps
it: the bytes are still mapped read-write. -/
def dropMeta (H : HeapState) (g : Meta) : HeapState :=
  { H with
    metas := H.metas.filter (fun x => x.addr != g.addr)
    slots := H.slots.filter fun s => match s.occ with
      | .group c => c != g.addr
      | .user _ => true }

/-- `free_meta(g)`: the zeroed meta at `a` joins the tail of the free-meta ring. -/
def freeQueue (H : HeapState) (a : BitVec 64) : HeapState :=
  match H.frees with
  | [] => { H with frees := [⟨a, a, a⟩] }
  | f :: _ =>
    { H with frees := (H.frees.map fun x =>
        let x₁ := if x.addr = H.freeAddrs.getLastD 0 then { x with next := a } else x
        if x.addr = f.addr then { x₁ with prev := a } else x₁) ++
        [⟨a, H.freeAddrs.getLastD 0, f.addr⟩] }

/-- **The outcomes of `nontrivial_free(g, idx)`** on the abstract heap, with the returned
`mapinfo`. Slot `idx` of `g` is in transit: its bits are clear and no `Slot` holds it. -/
inductive NtfRel : HeapState → Meta → Nat → HeapState → BitVec 64 × BitVec 64 → Prop
  /-- `a_or` alone: the group already has a free or available slot, or it heads its ring. -/
  | orOnly {H : HeapState} {g : Meta} {idx : Nat}
      (h : g.freed ||| g.avail ≠ 0 ∨ H.active g.sc = g.addr)
      (capacity : 16 * sizeClass g.sc ≤ g.stride) :
      NtfRel H g idx (H.updMetas (orMeta g idx)) (0, 0)
  /-- A full group off its ring goes back to the ring's tail, then `a_or`. -/
  | requeue {H : HeapState} {g : Meta} {idx : Nat}
      (hmask : g.freed ||| g.avail = 0) (hhead : H.active g.sc ≠ g.addr) (hsc : g.sc < 48)
      (capacity : 16 * sizeClass g.sc ≤ g.stride) :
      NtfRel H g idx ((queueState H g).updMetas (orMeta g idx)) (0, 0)
  /-- The last used slot of a mapped group: `g` leaves its ring and is freed; the caller unmaps
  `(g->mem, maplen·4096)`. -/
  | releaseMapped {H : HeapState} {g : Meta} {idx : Nat} (hg : g ∈ H.metas)
      (hall : selfMask idx + (g.freed ||| g.avail) = allMask32 g) (hmap : g.maplen ≠ 0) :
      NtfRel H g idx (freeQueue (dropMeta (unring H g) g) g.addr)
        (g.group, BitVec.ofNat 64 (g.maplen * 4096))
  /-- The last used slot of a nested group: `g` leaves its ring, the slot of the enclosing
  group `p` that held it is freed by the recursive call, then `g` is freed. -/
  | releaseNested {H : HeapState} {g : Meta} {idx : Nat} {H'' : HeapState}
      {mi : BitVec 64 × BitVec 64} (hg : g ∈ H.metas)
      (hall : selfMask idx + (g.freed ||| g.avail) = allMask32 g) (hmap : g.maplen = 0)
      {s : Slot} (hs : s ∈ H.slots) (hocc : s.occ = .group g.addr) {p : Meta}
      (hp : p ∈ (dropMeta (unring H g) g).metas) (hpo : p.addr = s.owner)
      (hrec : NtfRel (dropMeta (unring H g) g) p s.idx H'' mi) :
      NtfRel H g idx (freeQueue H'' g.addr) mi

end ProvableZdr.Mallocng
