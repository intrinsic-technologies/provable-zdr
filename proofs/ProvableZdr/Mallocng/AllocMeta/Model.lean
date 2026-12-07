import ProvableZdr.Mallocng.AllocMeta.Slots

/-!
# `alloc_meta`'s updates of the abstract heap

- `HeapWF.withCtx`: a new context keeps well-formedness given the clauses that read the context
  (the fields' ranges do not depend on its values).
- `issueAvail`: the next unissued slot of the tail area (`ctx.avail_meta`) issued:
  `avail_meta += 40`, `avail_meta_count -= 1`; the slot is an area slot no struct of the heap
  occupies (`availMeta_fresh`), issued afterwards (`issueAvail_issued`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

theorem tail_mem (hne : H.areas ≠ []) : H.tail ∈ H.areas := by
  unfold HeapState.tail
  rw [List.getLastD_eq_getLast? , List.getLast?_eq_getLast hne]
  exact List.getLast_mem hne

/-- A field of `H` with a new context has the range of a field of `H`, and is that field unless it
is a context or area field. -/
theorem fields_withCtx (ctx' : Ctx) {f : Field} (hf : f ∈ ({ H with ctx := ctx' } : HeapState).fields) :
    f ∈ H.fields ∨ f ∈ ({ H with ctx := ctx' } : HeapState).ctxFields ∨
      f ∈ ({ H with ctx := ctx' } : HeapState).areaFields := by
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact .inl (by unfold HeapState.fields; simp only [List.mem_append, hs, true_or])
  · exact .inl (by unfold HeapState.fields; simp only [List.mem_append, hs, true_or, or_true])
  · exact .inr (.inl hc)
  · exact .inr (.inr har)
  · change f ∈ H.metaFields at hme
    exact .inl (by unfold HeapState.fields; simp only [List.mem_append, hme, true_or, or_true])
  · change f ∈ H.freeMetaFields at hfr
    exact .inl (by unfold HeapState.fields; simp only [List.mem_append, hfr, true_or, or_true])
  · change f ∈ H.groupFields at hg
    exact .inl (by unfold HeapState.fields; simp only [List.mem_append, hg, true_or, or_true])
  · change f ∈ H.slotFields at hsl
    exact .inl (by unfold HeapState.fields; simp only [List.mem_append, hsl, true_or, or_true])
  · change f ∈ H.tailFields at ht
    exact .inl (by unfold HeapState.fields; simp only [List.mem_append, ht, or_true])

theorem ctxField_range {H' : HeapState} {f : Field} (hf : f ∈ H'.ctxFields) :
    ∃ f' ∈ H.ctxFields, f'.range = f.range := by
  have mem (f' : Field) (h : f' ∈ H.ctxFields) (hr : f'.range = f.range) :
      ∃ f' ∈ H.ctxFields, f'.range = f.range := ⟨f', h, hr⟩
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h
  · subst h; exact mem (HeapState.ctxField 0x0 8 H.ctx.secret) (by simp [HeapState.ctxFields]) rfl
  · subst h; exact mem (HeapState.ctxField 0x8 4 (H.ctx.initDone.setWidth 64)) (by simp [HeapState.ctxFields]) rfl
  · subst h; exact mem (HeapState.ctxField 0x10 8 H.freeHead) (by simp [HeapState.ctxFields]) rfl
  · subst h; exact mem (HeapState.ctxField 0x18 8 H.ctx.availMeta) (by simp [HeapState.ctxFields]) rfl
  · subst h; exact mem (HeapState.ctxField 0x20 8 (BitVec.ofNat 64 H.ctx.availMetaCount)) (by simp [HeapState.ctxFields]) rfl
  · subst h; exact mem (HeapState.ctxField 0x28 8 (BitVec.ofNat 64 H.ctx.availMetaAreaCount)) (by simp [HeapState.ctxFields]) rfl
  · subst h; exact mem (HeapState.ctxField 0x40 8 H.tail) (by simp [HeapState.ctxFields]) rfl
  · subst h; exact mem (HeapState.ctxField 0x48 8 H.ctx.availMetaAreas) (by simp [HeapState.ctxFields]) rfl
  · exact mem (HeapState.ctxField (0x50 + 8 * i) 8 (H.active i))
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))) rfl
  · subst h; exact mem (HeapState.ctxField 0x398 8 H.ctx.brk) (by simp [HeapState.ctxFields]) rfl

theorem areaField_range {ctx' : Ctx} {f : Field}
    (hf : f ∈ ({ H with ctx := ctx' } : HeapState).areaFields) :
    ∃ f' ∈ H.areaFields, f'.range = f.range := by
  unfold HeapState.areaFields at hf ⊢
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hf
  exact ⟨_, List.mem_map.2 ⟨A, hA, rfl⟩, rfl⟩

theorem field_range_withCtx (ctx' : Ctx) {f : Field}
    (hf : f ∈ ({ H with ctx := ctx' } : HeapState).fields) :
    ∃ f' ∈ H.fields, f'.range = f.range ∧ (f' = f ∨ f ∈ ({ H with ctx := ctx' } : HeapState).ctxFields ∨
      f ∈ ({ H with ctx := ctx' } : HeapState).areaFields) := by
  rcases fields_withCtx ctx' hf with h | h | h
  · exact ⟨f, h, rfl, .inl rfl⟩
  · obtain ⟨f', hf', hr⟩ := ctxField_range (H := H) h
    refine ⟨f', ?_, hr, .inr (.inl h)⟩
    unfold HeapState.fields; simp only [List.mem_append, hf', true_or, or_true]
  · obtain ⟨f', hf', hr⟩ := areaField_range h
    refine ⟨f', ?_, hr, .inr (.inr h)⟩
    unfold HeapState.fields; simp only [List.mem_append, hf', true_or, or_true]

theorem numDisjoint_self_false {r : Range} (h : NumDisjoint r r) (hr : 0 < r.2) : False := by
  unfold NumDisjoint at h; omega

/-- **A new context keeps well-formedness**, given the clauses that read it. -/
theorem HeapWF.withCtx (hwf : HeapWF E H) (ctx' : Ctx)
    (init : ctx'.initDone = 0 ∨ ctx'.initDone = 1)
    (empty : ctx'.initDone = 0 → H.areas = [] ∧ H.metas = [] ∧ H.frees = [] ∧ H.slots = [] ∧
      ∀ sc, H.rings sc = [])
    (issued : ∀ a ∈ H.metaAddrs ++ H.freeAddrs, ({ H with ctx := ctx' } : HeapState).Issued a)
    (availCount : ctx'.availMetaCount ≤ areaSlots)
    (availMeta : 0 < ctx'.availMetaCount → H.areas ≠ [] ∧
      ctx'.availMeta = H.tail + BitVec.ofNat 64 (areaHeader + metaBytes * (areaSlots - ctx'.availMetaCount)))
    (reserve : 0 < ctx'.availMetaAreaCount →
      ⟨ctx'.availMetaAreas, ctx'.availMetaAreaCount * 4096, .mmap, .reserve⟩ ∈ H.regions)
    (reserveAligned : 0 < ctx'.availMetaAreaCount → ctx'.availMetaAreas.toNat % 4096 = 0)
    (brkOk : ctx'.brk = 0 ∨ ctx'.brk = BitVec.allOnes 64 ∨ ctx'.brk.toNat % 4096 = 0) :
    HeapWF E { H with ctx := ctx' } := by
  have hl := hwf.layout
  refine ⟨init, empty, hwf.areaAligned, hwf.areaRegion, hwf.areasNodup, issued, hwf.metasNodup,
    availCount, availMeta, hwf.metaOk, hwf.classBounds, hwf.reuseSafe, hwf.groupOk, hwf.slotOk, hwf.slotKeys, hwf.ringClass,
    hwf.ringLinked, hwf.freeLinked, hwf.ringsNodup, hwf.ringTail, hwf.ringPartial, hwf.offRing,
    reserve, reserveAligned, brkOk, hwf.regionsDisjoint, hwf.regionsLow, hwf.regionsForeign, hwf.regionsCode, hwf.regionsCtx, ?_,
    hwf.allocsGroup, hwf.groupZone, ?_, hwf.staticApart, hwf.regionsPos, hwf.regionsAboveZero, hwf.regionsBelowTaskSize⟩
  · intro a ha f hf
    obtain ⟨f', hf', hr, -⟩ := field_range_withCtx ctx' hf
    rw [← hr]; exact hwf.allocsApart a ha f' hf'
  · intro g hg f hf
    obtain ⟨f', hf', hr, hsame⟩ := field_range_withCtx ctx' hf
    rcases hsame with rfl | hc | ha
    · exact hwf.headerExcl g hg f' hf'
    · right
      have hgz : (⟨g.group, 8, g.addr⟩ : Field) ∈ H.groupZoneFields := by
        unfold HeapState.groupZoneFields HeapState.groupFields
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨g, hg, by simp [HeapState.groupFieldsOf]⟩))
      obtain ⟨r, hr', -, h1, h2⟩ := hwf.groupZone _ hgz
      exact (NumDisjoint.within (ctxField_within hc) (show Within (g.group, 8) r.range from ⟨h1, h2⟩)
        (hwf.regionsCtx r hr').symm)
    · right
      have hgz : (⟨g.group, 8, g.addr⟩ : Field) ∈ H.groupZoneFields := by
        unfold HeapState.groupZoneFields HeapState.groupFields
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨g, hg, by simp [HeapState.groupFieldsOf]⟩))
      obtain ⟨r, hr', ⟨o, hko⟩, h1, h2⟩ := hwf.groupZone _ hgz
      unfold HeapState.areaFields at ha
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ha
      obtain ⟨prov, hreg⟩ := hwf.areaRegion A hA
      have hne : (⟨A, 4096, prov, .metaArea⟩ : Region) ≠ r := by
        intro h; subst h; cases hko
      exact NumDisjoint.within (show Within (A, 8) (A, 4096) from ⟨Nat.le_refl _, by simp⟩)
        (show Within (g.group, 8) r.range from ⟨h1, h2⟩) (hl.regions_disjoint hreg hr' hne)

/-! ## Issuing the next slot of the tail area -/

/-- `avail_meta += 40`, `avail_meta_count -= 1`. -/
def issueAvail (H : HeapState) : HeapState :=
  let c' : Ctx := { H.ctx with availMetaCount := H.ctx.availMetaCount - 1 }
  { H with ctx := { c' with availMeta := H.ctx.availMeta + 40 } }

theorem availMeta_areaSlot (hwf : HeapWF E H) (hpos : 0 < H.ctx.availMetaCount) :
    AreaSlot H H.ctx.availMeta := by
  obtain ⟨hne, heq⟩ := hwf.availMeta hpos
  exact ⟨H.tail, tail_mem hne, areaSlots - H.ctx.availMetaCount, by unfold areaSlots; omega, heq⟩

theorem availMeta_unissued {E H} (wf : HeapWF E H) (pos : 0 < H.ctx.availMetaCount) :
    ¬ H.Issued H.ctx.availMeta := by
  intro issued
  obtain ⟨hne,heq⟩ := wf.availMeta pos
  obtain ⟨A,hA,k,hk,hAk,hlim⟩ := issued
  have hal := wf.areaAligned A hA
  have hat := wf.areaAligned H.tail (tail_mem hne)
  have e1 := metaSlot_toNat hal hk
  have count : areaSlots - H.ctx.availMetaCount < areaSlots := by unfold areaSlots; omega
  have e2 := metaSlot_toNat hat count
  have eq : metaSlot A k = metaSlot H.tail (areaSlots - H.ctx.availMetaCount) := hAk.symm.trans heq
  have eqn := congrArg BitVec.toNat eq
  rw [e1, e2] at eqn
  have room := metaSlot_lt hk
  have endRoom := metaSlot_lt count
  have same : A = H.tail := by
    apply BitVec.eq_of_toNat_eq
    omega
  have := hlim same
  rw [same] at eqn
  simp only [areaHeader,metaBytes,areaSlots] at eqn this hk
  omega

theorem availMeta_fresh (hwf : HeapWF E H) (hpos : 0 < H.ctx.availMetaCount) :
    H.ctx.availMeta ∉ H.metaAddrs ++ H.freeAddrs :=
  fun ha => availMeta_unissued hwf hpos (hwf.issued _ ha)

theorem issueAvail_issued (hwf : HeapWF E H) (hpos : 0 < H.ctx.availMetaCount) :
    (issueAvail H).Issued H.ctx.availMeta := by
  obtain ⟨hne, heq⟩ := hwf.availMeta hpos
  refine ⟨H.tail, tail_mem hne, areaSlots - H.ctx.availMetaCount, by unfold areaSlots; omega, heq,
    fun _ => ?_⟩
  show areaSlots - H.ctx.availMetaCount < areaSlots - (H.ctx.availMetaCount - 1)
  have := hwf.availCount
  unfold areaSlots at this ⊢; omega

theorem HeapWF.issueAvail (hwf : HeapWF E H) (hpos : 0 < H.ctx.availMetaCount) :
    HeapWF E (issueAvail H) := by
  obtain ⟨hne, heq⟩ := hwf.availMeta hpos
  have hc := hwf.availCount
  refine hwf.withCtx _ hwf.init hwf.empty ?_ (by dsimp only; omega) ?_ hwf.reserve hwf.reserveAligned hwf.brkOk
  · intro a ha
    obtain ⟨A, hA, k, hk, hAk, hlim⟩ := hwf.issued a ha
    refine ⟨A, hA, k, hk, hAk, fun h => ?_⟩
    have := hlim h
    show k < areaSlots - (H.ctx.availMetaCount - 1)
    omega
  · intro hpos'
    dsimp only at hpos' ⊢
    refine ⟨hne, ?_⟩
    rw [heq, BitVec.add_assoc]
    congr 1
    simp only [areaHeader, metaBytes, areaSlots] at hc ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : 24 + 40 * (101 - H.ctx.availMetaCount) + 40 = 24 + 40 * (101 - (H.ctx.availMetaCount - 1)) := by omega
    rw [show (40 : BitVec 64).toNat = 40 from rfl]
    omega

end ProvableZdr.Mallocng
