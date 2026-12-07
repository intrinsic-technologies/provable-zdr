import ProvableZdr.Mallocng.AllocMeta.Model
import ProvableZdr.Mallocng.MemOps

/-!
# Context stores keep the heap in memory

`alloc_meta` updates context words between its stores into areas and metas. A run of stores into
the context realises the heap with the new context when every new context field holds afterwards
(`HeapMem.withCtx`): every other field lies outside the context. A context field holds across a
store to another context word (`ctxStore_keeps`) and a stored word holds its value
(`ctxStore_new`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

/-- With an unchanged secret (or no area), every field of the heap with a new context is a
context field or a field of the heap apart from the context (`fieldsWithout`). -/
theorem fields_withCtx' (ctx' : Ctx) (hsec : ctx'.secret = H.ctx.secret ∨ H.areas = []) {f : Field}
    (hf : f ∈ ({ H with ctx := ctx' } : HeapState).fields) :
    f ∈ ({ H with ctx := ctx' } : HeapState).ctxFields ∨ f ∈ H.fieldsWithout [] := by
  have ft : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l :=
    fun l => List.filter_eq_self.2 (fun _ _ => rfl)
  unfold HeapState.fields at hf
  unfold HeapState.fieldsWithout
  simp only [List.mem_append, List.not_mem_nil, not_false_eq_true, decide_true, ft] at hf ⊢
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact .inr (by simp only [hs, true_or])
  · exact .inr (by simp only [hs, true_or, or_true])
  · exact .inl hc
  · right
    have : f ∈ H.areaFields := by
      unfold HeapState.areaFields at har ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 har
      rcases hsec with h | h
      · exact List.mem_map.2 ⟨A, hA, by simp [h]⟩
      · rw [h] at hA; cases hA
    simp only [this, true_or, or_true]
  · change f ∈ H.metas.flatMap HeapState.metaFieldsOf at hme
    right; simp only [hme, true_or, or_true]
  · change f ∈ H.frees.flatMap HeapState.freeFieldsOf at hfr
    right; simp only [hfr, true_or, or_true]
  · change f ∈ H.groupFields at hg
    right; simp only [hg, true_or, or_true]
  · change f ∈ H.slotFields at hsl
    right; simp only [hsl, true_or, or_true]
  · change f ∈ H.tailFields at ht
    right; simp only [ht, or_true]

/-- **Context stores keep the heap in memory**, for the new context, when its fields hold. -/
theorem HeapMem.withCtx {m m' : KernelData} (hwf : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) (ctx' : Ctx) (hsec : ctx'.secret = H.ctx.secret ∨ H.areas = [])
    (hk : KeptBytes m m' [(ctxAddr, ctxSize)])
    (hctx : ∀ f ∈ ({ H with ctx := ctx' } : HeapState).ctxFields, f.Holds m') :
    HeapMem E m' { H with ctx := ctx' } := by
  have low : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by
    rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega
  refine ⟨fun f hf => ?_, fun r hr hrw => ⟨hk.readable (hmem.rw r hr hrw).1, hk.writable (hmem.rw r hr hrw).2⟩,
    ⟨hk.readable hmem.ctxRW.1, hk.writable hmem.ctxRW.2⟩⟩
  rcases fields_withCtx' ctx' hsec hf with h | h
  · exact hctx f h
  · exact (hmem.fields f (HeapState.fieldsWithout_sub h)).of_kept hinj hk fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨low, hwf.fieldsWithout_ctx h⟩

/-- A context word: 8 bytes at an 8-aligned offset of the context. -/
def CtxWord (off : Nat) : Prop := off % 8 = 0 ∧ off + 8 ≤ ctxSize

theorem ctxWord_toNat {off : Nat} (h : CtxWord off) :
    (ctxAddr + BitVec.ofNat 64 off).toNat = 0x417400 + off :=
  by rw [toNat_add_small (by rw [ctxAddr_toNat]; unfold CtxWord ctxSize at h; omega), ctxAddr_toNat]

/-- Every context field is 8 or 4 bytes at an 8-aligned offset. -/
theorem ctxField_word {f : Field} (hf : f ∈ H.ctxFields) :
    ∃ off, CtxWord off ∧ f.addr = ctxAddr + BitVec.ofNat 64 off ∧ (f.width = 8 ∨ f.width = 4) := by
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h <;>
    first
    | (subst h; exact ⟨_, by unfold CtxWord ctxSize; omega, rfl, by simp [HeapState.ctxField]⟩)
    | exact ⟨0x50 + 8 * i, by unfold CtxWord ctxSize; omega, rfl, by simp [HeapState.ctxField]⟩

/-- **A context field holds across a store to another context word.** -/
theorem ctxStore_keeps {m : KernelData} {f : Field} (hf : f ∈ H.ctxFields) (hh : f.Holds m)
    {off : Nat} (hoff : CtxWord off) (hne : f.addr ≠ ctxAddr + BitVec.ofNat 64 off)
    (val : BitVec 64) (hinj : AllInjective m) :
    f.Holds (memStore m (ctxAddr + BitVec.ofNat 64 off) val) := by
  obtain ⟨o, ho, ha, hw⟩ := ctxField_word hf
  have e1 := ctxWord_toNat ho
  have e2 := ctxWord_toNat hoff
  have hoo : o ≠ off := by intro h; subst h; exact hne ha
  have lo : (ctxAddr + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by
    rw [e2]; unfold CtxWord ctxSize at hoff; unfold Memory.userLimit; omega
  refine hh.of_kept hinj (KeptBytes.store m _ val) fun w hw' => ?_
  rw [List.mem_singleton] at hw'; subst hw'
  refine ⟨lo, ?_⟩
  simp only [Field.range, NumDisjoint, ha, e1, e2]
  unfold CtxWord at ho hoff
  rcases hw with h | h <;> rw [h] <;> omega

/-- A field at a context word holds across a store to another context word. -/
theorem ctxStore_keeps_word {m : KernelData} {f : Field} {o : Nat} (ho : CtxWord o)
    (ha : f.addr = ctxAddr + BitVec.ofNat 64 o) (hw : f.width = 8 ∨ f.width = 4) (hh : f.Holds m)
    {off : Nat} (hoff : CtxWord off) (hoo : o ≠ off) (val : BitVec 64) (hinj : AllInjective m) :
    f.Holds (memStore m (ctxAddr + BitVec.ofNat 64 off) val) := by
  have e1 := ctxWord_toNat ho
  have e2 := ctxWord_toNat hoff
  have lo : (ctxAddr + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by
    rw [e2]; unfold CtxWord ctxSize at hoff; unfold Memory.userLimit; omega
  refine hh.of_kept hinj (KeptBytes.store m _ val) fun w hw' => ?_
  rw [List.mem_singleton] at hw'; subst hw'
  refine ⟨lo, ?_⟩
  simp only [Field.range, NumDisjoint, ha, e1, e2]
  unfold CtxWord at ho hoff
  rcases hw with h | h <;> rw [h] <;> omega

/-- **A stored context word holds its value.** -/
theorem ctxStore_new {m : KernelData} {code : CodeMap}
    (hrw : Readable m ctxAddr ctxSize ∧ Writable code m ctxAddr ctxSize)
    {off : Nat} (hoff : CtxWord off) (val : BitVec 64) :
    (⟨ctxAddr + BitVec.ofNat 64 off, 8, val⟩ : Field).Holds
      (memStore m (ctxAddr + BitVec.ofNat 64 off) val) := by
  have e := ctxWord_toNat hoff
  have hsub1 : ctxAddr.toNat ≤ (ctxAddr + BitVec.ofNat 64 off).toNat := by rw [e, ctxAddr_toNat]; omega
  have hsub2 : (ctxAddr + BitVec.ofNat 64 off).toNat + 8 ≤ ctxAddr.toNat + ctxSize := by
    rw [e, ctxAddr_toNat]; unfold CtxWord ctxSize at hoff; unfold ctxSize; omega
  refine ⟨Readable.memStore (hrw.1.sub hsub1 hsub2) _ _, ?_⟩
  show memLoad (memStore m _ val) _ (8 * 8) = val.setWidth (8 * 8)
  rw [memLoad_memStore_kernel code m _ (by decide) (by decide) val (hrw.2.sub hsub1 hsub2)]
  exact (BitVec.setWidth_eq val).symm

/-! ## Issuing the next slot of the tail area, in memory -/

theorem ofNat_pred {n : Nat} (h : 0 < n) (h' : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (1 : BitVec 64).toNat = 1 from rfl]
  omega

theorem ctx_ne {a b : Nat} (ha : a < 0x3a0) (hb : b < 0x3a0) (h : a ≠ b) :
    ctxAddr + BitVec.ofNat 64 a ≠ ctxAddr + BitVec.ofNat 64 b := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_add_small (by rw [ctxAddr_toNat]; omega), toNat_add_small (by rw [ctxAddr_toNat]; omega)] at this
  omega

/-- **`avail_meta_count -= 1`, `avail_meta += 40`, in memory**: the two context stores realise
`issueAvail H`. -/
theorem HeapMem.ofIssueAvail {m : KernelData} (hwf : HeapWF E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) (hpos : 0 < H.ctx.availMetaCount) :
    HeapMem E (memStore (memStore m (ctxAddr + BitVec.ofNat 64 0x20)
      (BitVec.ofNat 64 H.ctx.availMetaCount - 1)) (ctxAddr + BitVec.ofNat 64 0x18)
        (H.ctx.availMeta + 40)) (issueAvail H) := by
  have hc := hwf.availCount
  let m₁ := memStore m (ctxAddr + BitVec.ofNat 64 0x20) (BitVec.ofNat 64 H.ctx.availMetaCount - 1)
  have w20 : CtxWord 0x20 := by unfold CtxWord ctxSize; omega
  have w18 : CtxWord 0x18 := by unfold CtxWord ctxSize; omega
  have hinj₁ : AllInjective m₁ := hinj.of_space (space_memStore _ _ _)
  have rw₁ : Readable m₁ ctxAddr ctxSize ∧ Writable E.code m₁ ctxAddr ctxSize :=
    ⟨Readable.memStore hmem.ctxRW.1 _ _, Writable.memStore hmem.ctxRW.2 _ _⟩
  have hk : KeptBytes m (memStore m₁ (ctxAddr + BitVec.ofNat 64 0x18) (H.ctx.availMeta + 40))
      [(ctxAddr, ctxSize)] := by
    have e20 := ctxWord_toNat w20
    have e18 := ctxWord_toNat w18
    have lo : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by
      rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega
    refine ((KeptBytes.refl m _).extend (KeptBytes.store m _ _) (List.mem_singleton_self _) ?_ ?_ lo).extend
      (KeptBytes.store m₁ _ _) (List.mem_singleton_self _) ?_ ?_ lo <;>
      simp only [e20, e18, ctxAddr_toNat, ctxSize] <;> omega
  have old (f : Field) (hf : f ∈ H.ctxFields) (h18 : f.addr ≠ ctxAddr + BitVec.ofNat 64 0x18)
      (h20 : f.addr ≠ ctxAddr + BitVec.ofNat 64 0x20) :
      f.Holds (memStore m₁ (ctxAddr + BitVec.ofNat 64 0x18) (H.ctx.availMeta + 40)) := by
    have hfH : f ∈ H.fields := by
      unfold HeapState.fields; simp only [List.mem_append, hf, true_or, or_true]
    exact ctxStore_keeps hf (ctxStore_keeps hf (hmem.fields f hfH) w20 h20 _ hinj) w18 h18 _ hinj₁
  refine HeapMem.withCtx hwf.layout hmem hinj _ (.inl rfl) hk ?_
  intro f hf
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h <;> try subst h
  · exact old _ (by simp [HeapState.ctxFields]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields, issueAvail]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields, issueAvail, HeapState.freeHead, HeapState.freeAddrs])
      (ctx_ne (by decide) (by decide) (by decide)) (ctx_ne (by decide) (by decide) (by decide))
  · exact ctxStore_new rw₁ w18 _
  · have e : BitVec.ofNat 64 (H.ctx.availMetaCount - 1) = BitVec.ofNat 64 H.ctx.availMetaCount - 1 :=
      (ofNat_pred hpos (by unfold areaSlots at hc; omega)).symm
    rw [e]
    exact ctxStore_keeps_word w20 rfl (.inl rfl) (ctxStore_new hmem.ctxRW w20 _) w18 (by decide) _ hinj₁
  · exact old _ (by simp [HeapState.ctxFields, issueAvail]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields, issueAvail, HeapState.tail]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields, issueAvail]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
      (ctx_ne (by omega) (by decide) (by omega)) (ctx_ne (by omega) (by decide) (by omega))
  · exact old _ (by simp [HeapState.ctxFields, issueAvail]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))

/-- **The issued slot cleared**: the 16 zero bytes at `avail_meta` keep the heap (no field lies
in a slot no struct occupies). -/
theorem HeapInv.issueAvail_clear {m : KernelData} (hwf : HeapWF E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) (hpos : 0 < H.ctx.availMetaCount) (z : BitVec 128) :
    let m₂ := memStore (memStore m (ctxAddr + BitVec.ofNat 64 0x20)
      (BitVec.ofNat 64 H.ctx.availMetaCount - 1)) (ctxAddr + BitVec.ofNat 64 0x18) (H.ctx.availMeta + 40)
    HeapMem E (memStore m₂ H.ctx.availMeta z) (issueAvail H) ∧
      AllInjective (memStore m₂ H.ctx.availMeta z) := by
  intro m₂
  have h₂ := HeapMem.ofIssueAvail hwf hmem hinj hpos
  have hwf' := HeapWF.issueAvail hwf hpos
  have hinj₂ : AllInjective m₂ :=
    (hinj.of_space (space_memStore _ _ _)).of_space (space_memStore _ _ _)
  have slot : AreaSlot (issueAvail H) H.ctx.availMeta := availMeta_areaSlot hwf hpos
  have fresh : H.ctx.availMeta ∉ (issueAvail H).metaAddrs ++ (issueAvail H).freeAddrs :=
    availMeta_fresh hwf hpos
  have low := hwf'.layout.slot_low slot
  refine ⟨h₂.frame hinj₂ (KeptBytes.store m₂ _ z) fun w hw => ?_, hinj₂.of_space (space_memStore _ _ _)⟩
  rw [List.mem_singleton] at hw; subst hw
  refine ⟨by simp only [metaBytes] at low; simp only [Nat.reduceDiv]; omega, fun f hf => ?_⟩
  have d := hwf'.layout.fields_apart_slot slot fresh hf
  simp only [NumDisjoint, metaBytes, Nat.reduceDiv] at d ⊢
  omega


/-! ## `init_done = 1` and the secret, in memory -/

/-- **A context field holds across a 4-byte store to another context word.** -/
theorem ctxStore_keeps32 {m : KernelData} {f : Field} (hf : f ∈ H.ctxFields) (hh : f.Holds m)
    {off : Nat} (hoff : CtxWord off) (hne : f.addr ≠ ctxAddr + BitVec.ofNat 64 off)
    (val : BitVec 32) (hinj : AllInjective m) :
    f.Holds (memStore m (ctxAddr + BitVec.ofNat 64 off) val) := by
  obtain ⟨o, ho, ha, hw⟩ := ctxField_word hf
  have e1 := ctxWord_toNat ho
  have e2 := ctxWord_toNat hoff
  have hoo : o ≠ off := by intro h; subst h; exact hne ha
  have lo : (ctxAddr + BitVec.ofNat 64 off).toNat + 4 ≤ Memory.userLimit := by
    rw [e2]; unfold CtxWord ctxSize at hoff; unfold Memory.userLimit; omega
  refine hh.of_kept hinj (KeptBytes.store m _ val) fun w hw' => ?_
  rw [List.mem_singleton] at hw'; subst hw'
  refine ⟨lo, ?_⟩
  simp only [Field.range, NumDisjoint, ha, e1, e2]
  unfold CtxWord at ho hoff
  rcases hw with h | h <;> rw [h] <;> omega

/-- With no area, meta, free meta or slot, every field is a static or a context field. -/
theorem fields_of_empty (ha : H.areas = []) (hm : H.metas = []) (hf : H.frees = [])
    (hs : H.slots = []) {f : Field} (h : f ∈ H.fields) :
    f ∈ rodataFields ++ globalFields ∨ f ∈ H.ctxFields := by
  unfold HeapState.fields HeapState.areaFields HeapState.metaFields HeapState.freeMetaFields
    HeapState.groupFields HeapState.slotFields HeapState.tailFields at h
  simp only [ha, hm, hf, hs, List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl (List.mem_append_left _ h)
  · exact .inl (List.mem_append_right _ h)
  · exact .inr h

/-- **`init_done = 1; secret = s`, in memory** (b12), before any area. -/
theorem HeapMem.ofInit {m : KernelData} (hl : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) (ha : H.areas = []) (sec : BitVec 64) :
    HeapMem E (memStore (memStore m (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32))
      (ctxAddr + BitVec.ofNat 64 0) sec) { H with ctx := { H.ctx with secret := sec, initDone := 1 } } := by
  let m₁ := memStore m (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32)
  have w8 : CtxWord 8 := by unfold CtxWord ctxSize; omega
  have w0 : CtxWord 0 := by unfold CtxWord ctxSize; omega
  have e8 := ctxWord_toNat w8
  have e0 := ctxWord_toNat w0
  have hinj₁ : AllInjective m₁ := hinj.of_space (space_memStore _ _ _)
  have rw₁ : Readable m₁ ctxAddr ctxSize ∧ Writable E.code m₁ ctxAddr ctxSize :=
    ⟨Readable.memStore hmem.ctxRW.1 _ _, Writable.memStore hmem.ctxRW.2 _ _⟩
  have lo : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by
    rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega
  have hk : KeptBytes m (memStore m₁ (ctxAddr + BitVec.ofNat 64 0) sec) [(ctxAddr, ctxSize)] := by
    refine ((KeptBytes.refl m _).extend (KeptBytes.store m _ _) (List.mem_singleton_self _) ?_ ?_ lo).extend
      (KeptBytes.store m₁ _ _) (List.mem_singleton_self _) ?_ ?_ lo <;>
      simp only [e8, e0, ctxAddr_toNat, ctxSize] <;> omega
  have old (f : Field) (hf : f ∈ H.ctxFields) (h8 : f.addr ≠ ctxAddr + BitVec.ofNat 64 8)
      (h0 : f.addr ≠ ctxAddr + BitVec.ofNat 64 0) :
      f.Holds (memStore m₁ (ctxAddr + BitVec.ofNat 64 0) sec) := by
    have hfH : f ∈ H.fields := by
      unfold HeapState.fields; simp only [List.mem_append, hf, true_or, or_true]
    exact ctxStore_keeps hf (ctxStore_keeps32 hf (hmem.fields f hfH) w8 h8 _ hinj) w0 h0 _ hinj₁
  refine HeapMem.withCtx hl hmem hinj _ (.inr ha) hk ?_
  intro f hf
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h <;> try subst h
  · exact ctxStore_new rw₁ w0 _
  · -- `init_done`, 4 bytes
    have wr8 : Writable E.code m (ctxAddr + BitVec.ofNat 64 8) 4 :=
      hmem.ctxRW.2.sub (by rw [e8, ctxAddr_toNat]; omega) (by rw [e8, ctxAddr_toNat]; unfold ctxSize; omega)
    show Readable _ (ctxAddr + BitVec.ofNat 64 8) 4 ∧
      memLoad _ (ctxAddr + BitVec.ofNat 64 8) (8 * 4) = ((1 : BitVec 32).setWidth 64).setWidth (8 * 4)
    refine ⟨Readable.memStore (Readable.memStore (hmem.ctxRW.1.sub (by rw [e8, ctxAddr_toNat]; omega)
      (by rw [e8, ctxAddr_toNat]; unfold ctxSize; omega)) _ _) _ _, ?_⟩
    show memLoad _ (ctxAddr + BitVec.ofNat 64 8) 32 = _
    rw [ProvableZdr.Llama2c.load_store_apart hinj₁ rfl (by rw [e8]; unfold Memory.userLimit; omega)
        (by rw [e0]; unfold Memory.userLimit; omega) (by simp only [NumDisjoint, e8, e0]; omega),
      memLoad_memStore_kernel E.code m _ (by decide) (by decide) _ wr8]
    decide
  · exact old _ (by simp [HeapState.ctxFields, HeapState.freeHead, HeapState.freeAddrs])
      (ctx_ne (by decide) (by decide) (by decide)) (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields, HeapState.tail]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (by simp [HeapState.ctxFields]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))
  · exact old _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
      (ctx_ne (by omega) (by decide) (by omega)) (ctx_ne (by omega) (by decide) (by omega))
  · exact old _ (by simp [HeapState.ctxFields]) (ctx_ne (by decide) (by decide) (by decide))
      (ctx_ne (by decide) (by decide) (by decide))

end ProvableZdr.Mallocng
