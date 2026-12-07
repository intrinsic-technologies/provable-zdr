import ProvableZdr.Mallocng.AllocMeta.Area
import ProvableZdr.Mallocng.AllocMeta.CtxMem

/-!
# A new meta area, in memory

From block 31 to block 15's end, `alloc_meta` stores the reserve's count and start
(`ctx + 0x28`, `ctx + 0x48`), links the area (the old tail's `next`, or `meta_area_head`: the word
`a₃`), sets `meta_area_tail` (`ctx + 0x40`), the area's `check` (the secret) and `nslots` (101, at
`p + 16`), then issues the first slot (`ctx + 0x20` = 100, `ctx + 0x18` = `p + 64`) and clears it
(`p + 24`, 16 bytes). `HeapMem.ofNewArea`: from the heap `H` with the new regions and break in
memory, the nine stores realise `issueAvail (linkArea H p regs cnt (p + 4096) b')`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

/-- The fields of the issued linked heap: an old non-context field, a context field, or the new
area's `check`. -/
theorem fields_newArea {p : BitVec 64} {regs : List Region} {cnt : Nat} {A' b' : BitVec 64}
    {f : Field} (hf : f ∈ (issueAvail (linkArea H p regs cnt A' b')).fields) :
    f ∈ H.fieldsWithout [] ∨ f ∈ (issueAvail (linkArea H p regs cnt A' b')).ctxFields ∨
      f = ⟨p, 8, H.ctx.secret⟩ := by
  rw [HeapState.fieldsWithout_nil]
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf ⊢
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact .inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs)))))))
  · exact .inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs)))))))
  · exact .inr (.inl hc)
  · change f ∈ (H.areas ++ [p]).map (fun A => (⟨A, 8, H.ctx.secret⟩ : Field)) at har
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at har
    rcases har with h | h
    · exact .inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by unfold HeapState.areaFields; exact h)))))))
    · exact .inr (.inr h)
  · exact .inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hme)))))
  · exact .inl (Or.inl (Or.inl (Or.inl (Or.inr hfr))))
  · exact .inl (Or.inl (Or.inl (Or.inr hg)))
  · exact .inl (Or.inl (Or.inr hsl))
  · exact .inl (Or.inr ht)

theorem ctxAt_toNat (o : Nat) (h : o < 0x3a0) : (ctxAddr + BitVec.ofNat 64 o).toNat = 0x417400 + o := by
  rw [toNat_add_small (by rw [ctxAddr_toNat]; omega), ctxAddr_toNat]

/-- A word stored by a run holds after the rest of it, when the rest misses it. -/
theorem stored_holds {code : CodeMap} {m m' : KernelData} {W : List Range} {a : BitVec 64}
    {w : Nat} (v : BitVec (8 * w)) (hw : w = 8 ∨ w = 4 ∨ w = 16) (hwr : Writable code m a w)
    (hrd : Readable m a w) (hinj : AllInjective m) (hk : KeptBytes (memStore m a v) m' W)
    (hW : ∀ x ∈ W, x.1.toNat + x.2 ≤ Memory.userLimit ∧ NumDisjoint (a, w) x)
    {val : BitVec 64} (hv : v = val.setWidth (8 * w)) :
    (⟨a, w, val⟩ : Field).Holds m' := by
  have h0 : (⟨a, w, val⟩ : Field).Holds (memStore m a v) := by
    refine ⟨Readable.memStore hrd _ _, ?_⟩
    show memLoad _ a (8 * w) = _
    rw [memLoad_memStore_kernel code m a (by omega) (by omega) v (by simpa using hwr), hv]
  exact h0.of_kept (hinj.of_space (space_memStore _ _ _)) hk fun x hx =>
    ⟨(hW x hx).1, (hW x hx).2⟩


/-- The store run from block 31 to block 15's end. -/
noncomputable def areaRun (m : KernelData) (p a₃ secret : BitVec 64) (cnt : Nat) : KernelData :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    (ctxAddr + BitVec.ofNat 64 0x28) (BitVec.ofNat 64 cnt))
    (ctxAddr + BitVec.ofNat 64 0x48) (p + 4096))
    a₃ p)
    (ctxAddr + BitVec.ofNat 64 0x40) p)
    p secret)
    (p + 16) (101 : BitVec 32))
    (ctxAddr + BitVec.ofNat 64 0x20) (100 : BitVec 64))
    (ctxAddr + BitVec.ofNat 64 0x18) (p + 24 + 40))
    (p + 24) (0 : BitVec 128)

/-- **A new meta area, in memory**: from the heap with the new regions and break in memory, the
run of block 31 to block 15 realises the issued linked heap. -/
theorem HeapMem.ofNewArea {m : KernelData} {p b' a₃ : BitVec 64} {regs : List Region} {cnt : Nat}
    (hl : HeapLayout E H)
    (hmem : HeapMem E m { H with regions := regs, ctx := { H.ctx with brk := b' } })
    (hinj : AllInjective m)
    (hrw : Readable m p 4096 ∧ Writable E.code m p 4096)
    (hpctx : NumDisjoint (p, 4096) (ctxAddr, ctxSize))
    (hpage : ∀ f ∈ H.fieldsWithout [], NumDisjoint f.range (p, 4096))
    (ha₃w : Writable E.code m a₃ 8)
    (ha₃f : ∀ f ∈ H.fieldsWithout [], NumDisjoint f.range (a₃, 8))
    (ha₃p : NumDisjoint (a₃, 8) (p, 4096))
    (ha₃c : a₃ = ctxAddr + BitVec.ofNat 64 0x38 ∨ NumDisjoint (a₃, 8) (ctxAddr, ctxSize)) :
    HeapMem E (areaRun m p a₃ H.ctx.secret cnt) (issueAvail (linkArea H p regs cnt (p + 4096) b')) := by
  -- the memories
  let c28 := ctxAddr + BitVec.ofNat 64 0x28
  let c48 := ctxAddr + BitVec.ofNat 64 0x48
  let c40 := ctxAddr + BitVec.ofNat 64 0x40
  let c20 := ctxAddr + BitVec.ofNat 64 0x20
  let c18 := ctxAddr + BitVec.ofNat 64 0x18
  let m₁ := memStore m c28 (BitVec.ofNat 64 cnt)
  let m₂ := memStore m₁ c48 (p + 4096)
  let m₃ := memStore m₂ a₃ p
  let m₄ := memStore m₃ c40 p
  let m₅ := memStore m₄ p H.ctx.secret
  let m₆ := memStore m₅ (p + 16) (101 : BitVec 32)
  let m₇ := memStore m₆ c20 (100 : BitVec 64)
  let m₈ := memStore m₇ c18 (p + 24 + 40)
  have K₈ : KeptBytes m₈ (areaRun m p a₃ H.ctx.secret cnt) [(p + 24, 16)] := KeptBytes.store _ _ _
  have K₇ : KeptBytes m₇ (areaRun m p a₃ H.ctx.secret cnt) [(c18, 8), (p + 24, 16)] :=
    (KeptBytes.store m₇ c18 _).trans K₈
  have K₆ : KeptBytes m₆ (areaRun m p a₃ H.ctx.secret cnt) [(c20, 8), (c18, 8), (p + 24, 16)] :=
    (KeptBytes.store m₆ c20 _).trans K₇
  have K₅ : KeptBytes m₅ (areaRun m p a₃ H.ctx.secret cnt)
      [(p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)] := (KeptBytes.store m₅ (p + 16) _).trans K₆
  have K₄ : KeptBytes m₄ (areaRun m p a₃ H.ctx.secret cnt)
      [(p, 8), (p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)] := (KeptBytes.store m₄ p _).trans K₅
  have K₃ : KeptBytes m₃ (areaRun m p a₃ H.ctx.secret cnt)
      [(c40, 8), (p, 8), (p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)] :=
    (KeptBytes.store m₃ c40 _).trans K₄
  have K₂ : KeptBytes m₂ (areaRun m p a₃ H.ctx.secret cnt)
      [(a₃, 8), (c40, 8), (p, 8), (p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)] :=
    (KeptBytes.store m₂ a₃ _).trans K₃
  have K₁ : KeptBytes m₁ (areaRun m p a₃ H.ctx.secret cnt)
      [(c48, 8), (a₃, 8), (c40, 8), (p, 8), (p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)] :=
    (KeptBytes.store m₁ c48 _).trans K₂
  have K₀ : KeptBytes m (areaRun m p a₃ H.ctx.secret cnt)
      [(c28, 8), (c48, 8), (a₃, 8), (c40, 8), (p, 8), (p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)] :=
    (KeptBytes.store m c28 _).trans K₁
  -- arithmetic
  have c0 := ctxAddr_toNat
  have e28 : c28.toNat = 0x417400 + 0x28 := ctxAt_toNat _ (by decide)
  have e28' : (ctxAddr + BitVec.ofNat 64 0x28).toNat = 0x417400 + 0x28 := ctxAt_toNat _ (by decide)
  have e48 : c48.toNat = 0x417400 + 0x48 := ctxAt_toNat _ (by decide)
  have e48' : (ctxAddr + BitVec.ofNat 64 0x48).toNat = 0x417400 + 0x48 := ctxAt_toNat _ (by decide)
  have e40 : c40.toNat = 0x417400 + 0x40 := ctxAt_toNat _ (by decide)
  have e40' : (ctxAddr + BitVec.ofNat 64 0x40).toNat = 0x417400 + 0x40 := ctxAt_toNat _ (by decide)
  have e20 : c20.toNat = 0x417400 + 0x20 := ctxAt_toNat _ (by decide)
  have e20' : (ctxAddr + BitVec.ofNat 64 0x20).toNat = 0x417400 + 0x20 := ctxAt_toNat _ (by decide)
  have e18 : c18.toNat = 0x417400 + 0x18 := ctxAt_toNat _ (by decide)
  have e18' : (ctxAddr + BitVec.ofNat 64 0x18).toNat = 0x417400 + 0x18 := ctxAt_toNat _ (by decide)
  have lowP := hrw.1.1
  have e16 : (p + 16).toNat = p.toNat + 16 := toNat_add_small (c := 16) (by unfold Memory.userLimit at lowP; omega)
  have e24 : (p + 24).toNat = p.toNat + 24 := toNat_add_small (c := 24) (by unfold Memory.userLimit at lowP; omega)
  have low₃ := ha₃w.1
  simp only [NumDisjoint, c0, ctxSize] at hpctx
  have ul : Memory.userLimit ≥ 0x417400 + 0x3a0 := by unfold Memory.userLimit; omega
  -- what every store range satisfies for the three kinds of field
  have oldApart : ∀ f ∈ H.fieldsWithout [], ∀ x ∈
      [(c28, 8), (c48, 8), (a₃, 8), (c40, 8), (p, 8), (p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)],
      x.1.toNat + x.2 ≤ Memory.userLimit ∧ NumDisjoint f.range x := by
    intro f hf x hx
    have hc := hl.fieldsWithout_ctx hf
    have hp := hpage f hf
    have h3 := ha₃f f hf
    simp only [NumDisjoint, c0, ctxSize, Field.range] at hc hp h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [NumDisjoint, Field.range, e28, e48, e40, e20, e18, e28', e48', e40', e20', e18', e16, e24] <;> omega
  have a₃n : a₃.toNat = 0x417400 + 0x38 ∨ a₃.toNat + 8 ≤ 0x417400 ∨ 0x417400 + 0x3a0 ≤ a₃.toNat := by
    rcases ha₃c with h | h
    · exact .inl (by rw [h]; exact ctxAt_toNat _ (by decide))
    · simp only [NumDisjoint, c0, ctxSize] at h; omega
  have ctxApart : ∀ (o w : Nat) (val : BitVec 64), o + w ≤ 0x3a0 → 0 < w → w ≤ 8 → o % 8 = 0 →
      o ∉ [0x18, 0x20, 0x28, 0x38, 0x40, 0x48] → ∀ x ∈
      [(c28, 8), (c48, 8), (a₃, 8), (c40, 8), (p, 8), (p + 16, 4), (c20, 8), (c18, 8), (p + 24, 16)],
      x.1.toNat + x.2 ≤ Memory.userLimit ∧ NumDisjoint (HeapState.ctxField o w val).range x := by
    intro o w val hw hw0 hw8 hal ho x hx
    have eo := ctxAt_toNat o (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [NumDisjoint, Field.range, HeapState.ctxField, e28, e48, e40, e20, e18, e28', e48', e40', e20', e18', e16, e24, eo] <;>
      omega
  -- what memory held before the run
  let X : HeapState := { H with regions := regs, ctx := { H.ctx with brk := b' } }
  have oldHolds : ∀ f ∈ H.fieldsWithout [], f.Holds m := fun f hf =>
    hmem.fields f (HeapState.fieldsWithout_sub (H := X) (as := []) (by exact hf))
  have ctxHolds : ∀ f ∈ X.ctxFields, f.Holds m := fun f hf => hmem.fields f (HeapState.ctx_mem_fields hf)
  have rw' : ∀ (o : Nat), o + 8 ≤ ctxSize →
      Readable m (ctxAddr + BitVec.ofNat 64 o) 8 ∧ Writable E.code m (ctxAddr + BitVec.ofNat 64 o) 8 := by
    intro o h
    have e := ctxAt_toNat o (by unfold ctxSize at h; omega)
    exact ⟨hmem.ctxRW.1.sub (by rw [e, c0]; omega) (by rw [e, c0]; unfold ctxSize at h ⊢; omega),
      hmem.ctxRW.2.sub (by rw [e, c0]; omega) (by rw [e, c0]; unfold ctxSize at h ⊢; omega)⟩
  have rp8 : Readable m p 8 ∧ Writable E.code m p 8 :=
    ⟨hrw.1.sub (Nat.le_refl _) (by omega), hrw.2.sub (Nat.le_refl _) (by omega)⟩
  have numeric : ∀ (a : BitVec 64) (n : Nat) (L : List Range), (∀ x ∈ L,
      x.1.toNat + x.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n) x) → ∀ x ∈ L,
      x.1.toNat + x.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n) x := fun _ _ _ h => h
  refine ⟨fun f hf => ?_, fun r hr hrw' => ⟨K₀.readable (hmem.rw r hr hrw').1,
    K₀.writable (hmem.rw r hr hrw').2⟩, ⟨K₀.readable hmem.ctxRW.1, K₀.writable hmem.ctxRW.2⟩⟩
  rcases fields_newArea hf with h | h | rfl
  · exact (oldHolds f h).of_kept hinj K₀ (oldApart f h)
  · unfold HeapState.ctxFields at h
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
      or_false] at h
    rcases h with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h <;> try subst h
    · exact (ctxHolds _ (by simp [HeapState.ctxFields, X, issueAvail, linkArea])).of_kept hinj K₀
        (ctxApart 0 8 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (ctxHolds _ (by simp [HeapState.ctxFields, X, issueAvail, linkArea])).of_kept hinj K₀
        (ctxApart 8 4 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (ctxHolds _ (by simp [HeapState.ctxFields, X, issueAvail, linkArea, HeapState.freeHead,
        HeapState.freeAddrs])).of_kept hinj K₀
        (ctxApart 0x10 8 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · -- `avail_meta`, the run's eighth store
      refine stored_holds (code := E.code) (w := 8) (p + 24 + 40) (.inl rfl)
        (by simp only [m₇, m₆, m₅, m₄, m₃, m₂, m₁, ProvableZdr.Llama2c.writable_memStore_iff]; exact (rw' 0x18 (by decide)).2)
        (by simp only [m₇, m₆, m₅, m₄, m₃, m₂, m₁, ProvableZdr.Llama2c.readable_memStore_iff]; exact (rw' 0x18 (by decide)).1)
        (by simp only [m₇, m₆, m₅, m₄, m₃, m₂, m₁]; exact hinj.of_space (by simp)) K₈ ?_ ?_
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
        simp only [NumDisjoint, e18, e18', e24]; omega
      · simp only [issueAvail, linkArea, areaHeader]; exact (BitVec.setWidth_eq _).symm
    · -- `avail_meta_count`, the seventh
      refine stored_holds (code := E.code) (w := 8) (100 : BitVec 64) (.inl rfl)
        (by simp only [m₆, m₅, m₄, m₃, m₂, m₁, ProvableZdr.Llama2c.writable_memStore_iff]; exact (rw' 0x20 (by decide)).2)
        (by simp only [m₆, m₅, m₄, m₃, m₂, m₁, ProvableZdr.Llama2c.readable_memStore_iff]; exact (rw' 0x20 (by decide)).1)
        (by simp only [m₆, m₅, m₄, m₃, m₂, m₁]; exact hinj.of_space (by simp)) K₇ ?_ ?_
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp only [NumDisjoint, e20, e18, e20', e18', e24] <;> omega
      · simp only [issueAvail, linkArea, areaSlots]; decide
    · -- the reserve's count, the first
      refine stored_holds (code := E.code) (w := 8) (BitVec.ofNat 64 cnt) (.inl rfl) (rw' 0x28 (by decide)).2
        (rw' 0x28 (by decide)).1 hinj K₁ ?_ ?_
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [NumDisjoint, e28, e48, e40, e20, e18, e28', e48', e40', e20', e18', e16, e24] <;> omega
      · simp only [issueAvail, linkArea]; exact (BitVec.setWidth_eq _).symm
    · -- `meta_area_tail`, the fourth
      refine stored_holds (code := E.code) (w := 8) p (.inl rfl)
        (by simp only [m₃, m₂, m₁, ProvableZdr.Llama2c.writable_memStore_iff]; exact (rw' 0x40 (by decide)).2)
        (by simp only [m₃, m₂, m₁, ProvableZdr.Llama2c.readable_memStore_iff]; exact (rw' 0x40 (by decide)).1)
        (by simp only [m₃, m₂, m₁]; exact hinj.of_space (by simp)) K₄ ?_ ?_
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp only [NumDisjoint, e40, e20, e18, e40', e20', e18', e16, e24] <;> omega
      · show p = ((issueAvail (linkArea H p regs cnt (p + 4096) b')).tail).setWidth 64
        rw [BitVec.setWidth_eq]; exact (linkArea_tail H p regs cnt (p + 4096) b').symm
    · -- the reserve's start, the second
      refine stored_holds (code := E.code) (w := 8) (p + 4096) (.inl rfl)
        (by simp only [m₁, ProvableZdr.Llama2c.writable_memStore_iff]; exact (rw' 0x48 (by decide)).2)
        (by simp only [m₁, ProvableZdr.Llama2c.readable_memStore_iff]; exact (rw' 0x48 (by decide)).1)
        (by simp only [m₁]; exact hinj.of_space (by simp)) K₂ ?_ ?_
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [NumDisjoint, e48, e40, e20, e18, e48', e40', e20', e18', e16, e24] <;> omega
      · simp only [issueAvail, linkArea]; exact (BitVec.setWidth_eq _).symm
    · exact (ctxHolds _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))).of_kept hinj K₀
        (ctxApart (0x50 + 8 * i) 8 _ (by omega) (by decide) (by decide) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    · exact (ctxHolds _ (by simp [HeapState.ctxFields, X, issueAvail, linkArea])).of_kept hinj K₀
        (ctxApart 0x398 8 _ (by decide) (by decide) (by decide) (by decide) (by decide))
  · -- the new area's `check`, the fifth
    refine stored_holds (code := E.code) (w := 8) H.ctx.secret (.inl rfl)
      (by simp only [m₄, m₃, m₂, m₁, ProvableZdr.Llama2c.writable_memStore_iff]; exact rp8.2)
      (by simp only [m₄, m₃, m₂, m₁, ProvableZdr.Llama2c.readable_memStore_iff]; exact rp8.1)
      (by simp only [m₄, m₃, m₂, m₁]; exact hinj.of_space (by simp)) K₅ ?_ ?_
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [NumDisjoint, e20, e18, e20', e18', e16, e24] <;> omega
    · exact (BitVec.setWidth_eq _).symm

end ProvableZdr.Mallocng
