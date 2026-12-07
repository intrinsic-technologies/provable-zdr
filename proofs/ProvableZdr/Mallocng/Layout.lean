import ProvableZdr.Mallocng.Inv

/-!
# Layout lemmas: which fields a heap store can touch

The heap functions store into a meta struct (40 bytes), a context word, or a group's
back-pointer. These lemmas show every *other* field of the heap is apart from such a store, from
the layout clauses of `HeapWF` (C2, C3, C9, L1–L3), and give the frame rule that carries every
untouched field across a footprint (`fields_of_kept`).

All heap addresses lie below `Memory.userLimit = 2^47`, so adding a struct offset never wraps.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

/-- `x` lies inside `r`. -/
def Within (x r : Range) : Prop := r.1.toNat ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ r.1.toNat + r.2

theorem NumDisjoint.within {x y r s : Range} (hx : Within x r) (hy : Within y s)
    (h : NumDisjoint r s) : NumDisjoint x y := by
  unfold NumDisjoint Within at *; omega

theorem pairwise_of_mem {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hne
    · subst ha'; exact h.1 b hb'
    · subst hb'; exact hR _ _ (h.1 a ha')
    · exact pairwise_of_mem hR h.2 ha' hb' hne

theorem toNat_add_small {a : BitVec 64} {c : Nat} (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

theorem ctxAddr_toNat : ctxAddr.toNat = 0x417400 := rfl

variable {E : HeapEnv} {H : HeapState}

namespace HeapLayout

theorem regions_disjoint (hwf : HeapLayout E H) {r s : Region} (hr : r ∈ H.regions)
    (hs : s ∈ H.regions) (hne : r ≠ s) : NumDisjoint r.range s.range :=
  pairwise_of_mem (fun _ _ h => NumDisjoint.symm h) hwf.regionsDisjoint hr hs hne

/-- A meta struct (in use or free) is slot `k` of a page-aligned meta area, inside the area's
region, below the user limit. -/
theorem issued_within (hwf : HeapLayout E H) {a : BitVec 64} (ha : a ∈ H.metaAddrs ++ H.freeAddrs) :
    ∃ A ∈ H.areas, ∃ k < areaSlots, a = metaSlot A k ∧ A.toNat % 4096 = 0 ∧
      A.toNat + 4096 ≤ Memory.userLimit ∧ a.toNat = A.toNat + (areaHeader + metaBytes * k) ∧
      ∃ prov, (⟨A, 4096, prov, .metaArea⟩ : Region) ∈ H.regions := by
  obtain ⟨A, hA, k, hk, rfl, -⟩ := hwf.issued a ha
  obtain ⟨prov, hreg⟩ := hwf.areaRegion A hA
  have hal := hwf.areaAligned A hA
  have hlow := hwf.regionsLow _ hreg
  exact ⟨A, hA, k, hk, rfl, hal, hlow, metaSlot_toNat hal hk, prov, hreg⟩

theorem struct_within (hwf : HeapLayout E H) {a : BitVec 64} (ha : a ∈ H.metaAddrs ++ H.freeAddrs) :
    ∃ r ∈ H.regions, r.kind = .metaArea ∧ Within (a, metaBytes) r.range ∧
      r.base.toNat + r.len ≤ Memory.userLimit := by
  obtain ⟨A, -, k, hk, -, -, hlow, hv, prov, hreg⟩ := hwf.issued_within ha
  refine ⟨_, hreg, rfl, ?_, hlow⟩
  have := metaSlot_lt hk
  simp only [Within, Region.range]
  simp only [areaHeader, metaBytes, areaSlots] at hv hk this ⊢
  omega

theorem struct_low (hwf : HeapLayout E H) {a : BitVec 64} (ha : a ∈ H.metaAddrs ++ H.freeAddrs) :
    a.toNat + metaBytes ≤ Memory.userLimit := by
  obtain ⟨r, -, -, hw, hl⟩ := hwf.struct_within ha
  unfold Within at hw; simp only [Region.range] at hw; omega

/-- Distinct meta structs are disjoint. -/
theorem structs_disjoint (hwf : HeapLayout E H) {a b : BitVec 64}
    (ha : a ∈ H.metaAddrs ++ H.freeAddrs) (hb : b ∈ H.metaAddrs ++ H.freeAddrs) (hne : a ≠ b) :
    NumDisjoint (a, metaBytes) (b, metaBytes) := by
  obtain ⟨A, hA, k, hk, rfl, hAal, -, hav, pa, hra⟩ := hwf.issued_within ha
  obtain ⟨B, hB, j, hj, rfl, hBal, -, hbv, pb, hrb⟩ := hwf.issued_within hb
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

/-- A meta struct is apart from the context. -/
theorem struct_ctx (hwf : HeapLayout E H) {a : BitVec 64} (ha : a ∈ H.metaAddrs ++ H.freeAddrs) :
    NumDisjoint (a, metaBytes) (ctxAddr, ctxSize) := by
  obtain ⟨r, hr, -, hw, -⟩ := hwf.struct_within ha
  exact NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.regionsCtx r hr)

/-- A meta struct is apart from every group, slot and tail field. -/
theorem struct_groupZone (hwf : HeapLayout E H) {a : BitVec 64}
    (ha : a ∈ H.metaAddrs ++ H.freeAddrs) {f : Field} (hf : f ∈ H.groupZoneFields) :
    NumDisjoint f.range (a, metaBytes) := by
  obtain ⟨r, hr, hk, hw, -⟩ := hwf.struct_within ha
  obtain ⟨s, hs, ⟨o, hko⟩, h1, h2⟩ := hwf.groupZone f hf
  have hne : s ≠ r := by intro h; subst h; rw [hk] at hko; cases hko
  exact NumDisjoint.within (show Within f.range s.range from ⟨h1, h2⟩) hw
    (hwf.regions_disjoint hs hr hne)

/-- A meta struct is apart from the static fields. -/
theorem struct_static (hwf : HeapLayout E H) {a : BitVec 64}
    (ha : a ∈ H.metaAddrs ++ H.freeAddrs) {f : Field} (hf : f ∈ rodataFields ++ globalFields) :
    NumDisjoint f.range (a, metaBytes) := by
  obtain ⟨r, hr, -, hw, -⟩ := hwf.struct_within ha
  exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (hwf.staticApart r hr f hf).symm

/-- A meta struct is apart from every area's `check` word. -/
theorem struct_area (hwf : HeapLayout E H) {a : BitVec 64}
    (ha : a ∈ H.metaAddrs ++ H.freeAddrs) {A' : BitVec 64} (hA' : A' ∈ H.areas) :
    NumDisjoint (A', 8) (a, metaBytes) := by
  obtain ⟨A, hA, k, hk, rfl, hAal, -, hav, pa, hra⟩ := hwf.issued_within ha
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

end HeapLayout

/-- A context field lies inside the context. -/
theorem ctxField_within {f : Field} {H : HeapState} (hf : f ∈ H.ctxFields) :
    Within f.range (ctxAddr, ctxSize) := by
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  have key : ∀ off w v, off + w ≤ ctxSize →
      Within (HeapState.ctxField off w v).range (ctxAddr, ctxSize) := by
    intro off w v h
    simp only [Within, HeapState.ctxField, Field.range]
    rw [toNat_add_small (by rw [ctxAddr_toNat]; unfold ctxSize at h; omega)]
    omega
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h <;>
    (try subst h) <;> apply key <;> unfold ctxSize <;> omega

/-- A meta field lies inside its struct. -/
theorem metaField_within {g : Meta} (hlow : g.addr.toNat + metaBytes ≤ Memory.userLimit)
    {f : Field} (hf : f ∈ HeapState.metaFieldsOf g) : Within f.range (g.addr, metaBytes) := by
  unfold HeapState.metaFieldsOf at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  have e : ∀ c : Nat, c < 40 → (g.addr + BitVec.ofNat 64 c).toNat = g.addr.toNat + c :=
    fun c hc => toNat_add_small (by unfold Memory.userLimit metaBytes at hlow; omega)
  simp only [metaBytes] at hlow ⊢
  rcases hf with h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [Within, Field.range] <;>
    first
    | omega
    | (rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e 8 (by decide)]; omega)
    | (rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e 16 (by decide)]; omega)
    | (rw [show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e 0x18 (by decide)]; omega)
    | (rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e 0x1c (by decide)]; omega)
    | (rw [show (0x20 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e 0x20 (by decide)]; omega)

/-- A free meta's link fields lie inside its struct. -/
theorem freeField_within {x : FreeMeta} (hlow : x.addr.toNat + metaBytes ≤ Memory.userLimit)
    {f : Field} (hf : f ∈ HeapState.freeFieldsOf x) : Within f.range (x.addr, metaBytes) := by
  unfold HeapState.freeFieldsOf at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  simp only [metaBytes] at hlow ⊢
  rcases hf with h | h <;> subst h <;> simp only [Within, Field.range]
  · omega
  · rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      toNat_add_small (by unfold Memory.userLimit at hlow; omega)]
    omega

namespace HeapLayout

/-- **Every field of the heap that is not one of the struct's own fields is apart from the meta
struct at `a`.** -/
theorem fields_apart_struct (hwf : HeapLayout E H) {a : BitVec 64}
    (ha : a ∈ H.metaAddrs ++ H.freeAddrs) {f : Field} (hf : f ∈ H.fields)
    (hm : ∀ g ∈ H.metas, g.addr = a → f ∉ HeapState.metaFieldsOf g)
    (hx : ∀ x ∈ H.frees, x.addr = a → f ∉ HeapState.freeFieldsOf x) :
    NumDisjoint f.range (a, metaBytes) := by
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact hwf.struct_static ha (List.mem_append_left _ hs)
  · exact hwf.struct_static ha (List.mem_append_right _ hs)
  · exact NumDisjoint.within (ctxField_within hc) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (hwf.struct_ctx ha).symm
  · unfold HeapState.areaFields at har
    obtain ⟨A', hA', rfl⟩ := List.mem_map.1 har
    exact hwf.struct_area ha hA'
  · unfold HeapState.metaFields at hme
    obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.1 hme
    have hga : g.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem hg)
    have hne : g.addr ≠ a := fun h => hm g hg h hfg
    exact NumDisjoint.within (metaField_within (hwf.struct_low hga) hfg)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.structs_disjoint hga ha hne)
  · unfold HeapState.freeMetaFields at hfr
    obtain ⟨x, hxm, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem hxm)
    have hne : x.addr ≠ a := fun h => hx x hxm h hfx
    exact NumDisjoint.within (freeField_within (hwf.struct_low hxa) hfx)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (hwf.structs_disjoint hxa ha hne)
  · exact hwf.struct_groupZone ha (List.mem_append_left _ (List.mem_append_left _ hg))
  · exact hwf.struct_groupZone ha (List.mem_append_left _ (List.mem_append_right _ hsl))
  · exact hwf.struct_groupZone ha (List.mem_append_right _ ht)

end HeapLayout

/-- The frame rule: across a footprint `W`, every field apart from `W` keeps holding. -/
theorem Field.Holds.of_kept {m m' : KernelData} {W : List Range} {f : Field}
    (hinj : AllInjective m) (hk : KeptBytes m m' W) (h : f.Holds m)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint f.range w) :
    f.Holds m' := by
  refine ⟨hk.readable h.1, ?_⟩
  rw [← h.2]
  apply hk.load_disj hinj (by have := h.1.1; omega)
  intro w hw
  exact ⟨(hW w hw).1, by
    have := (hW w hw).2; simp only [Field.range] at this; rwa [show 8 * f.width / 8 = f.width by omega]⟩

/-- **Fields across a footprint**: every field of `F'` is a field of `F` apart from the
footprint, or holds directly. -/
theorem fields_of_kept {m m' : KernelData} {F F' : List Field} {W : List Range}
    (hinj : AllInjective m) (hk : KeptBytes m m' W) (hF : ∀ f ∈ F, f.Holds m)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit)
    (h : ∀ f ∈ F', (f ∈ F ∧ ∀ w ∈ W, NumDisjoint f.range w) ∨ f.Holds m') :
    ∀ f ∈ F', f.Holds m' := by
  intro f hf
  rcases h f hf with ⟨hfF, hap⟩ | hh
  · exact (hF f hfF).of_kept hinj hk fun w hw => ⟨hW w hw, hap w hw⟩
  · exact hh

end ProvableZdr.Mallocng
