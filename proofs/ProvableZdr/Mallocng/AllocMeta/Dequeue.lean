import ProvableZdr.Mallocng.NtfWF
import ProvableZdr.Mallocng.AllocMeta.Slots

/-!
# `alloc_meta`'s path (ii): the free-meta ring loses its head

`dequeue_head(&ctx.free_meta_head)` (inlined in `alloc_meta`, blocks 2–4, 45, 46): with one
member the ring becomes empty; with two or more, `m->prev->next = m->next`,
`m->next->prev = m->prev` and the head moves to `m->next`. On the abstract heap that is
`dequeueFree`: the frees lose their head, and the last member and the new head are relinked
(`relinkFree`). The ring stays linked (`freeLinked_dequeueFree`) and the heap well formed
(`HeapWF.dequeueFree`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

/-- The two stores of the unlink: the member at `pv` gets `next := nx`, then the member at `nx`
gets `prev := pv`. -/
def relinkFree (pv nx : BitVec 64) (x : FreeMeta) : FreeMeta :=
  let x₁ := if x.addr = pv then { x with next := nx } else x
  if x.addr = nx then { x₁ with prev := pv } else x₁

theorem relinkFree_addr (pv nx : BitVec 64) (x : FreeMeta) : (relinkFree pv nx x).addr = x.addr := by
  unfold relinkFree; split <;> split <;> rfl

/-- **`dequeue_head` on the abstract heap.** -/
def dequeueFree (H : HeapState) : HeapState :=
  match H.frees with
  | [] => H
  | [_] => { H with frees := [] }
  | f :: g :: rest => { H with frees := (g :: rest).map (relinkFree f.prev f.next) }

theorem dequeueFree_eq (H : HeapState) :
    dequeueFree H = { H with frees := (dequeueFree H).frees } := by
  unfold dequeueFree; split <;> rfl

theorem freeAddrs_dequeueFree (H : HeapState) :
    (dequeueFree H).freeAddrs = H.freeAddrs.tail := by
  unfold dequeueFree HeapState.freeAddrs
  split
  · next h => simp [h]
  · next h => simp [h]
  · next f g rest h =>
    simp [h, relinkFree_addr, Function.comp_def]

theorem getD_tail (A : List (BitVec 64)) {k : Nat} (hk : k + 1 < A.length) :
    A.tail.getD k 0 = A.getD (k + 1) 0 := by
  cases A with
  | nil => simp at hk
  | cons a A => simp

/-- **The free ring stays linked** when its head leaves. -/
theorem freeLinked_dequeueFree (hnd : H.freeAddrs.Nodup) (hl : FreeLinked H) :
    FreeLinked (dequeueFree H) := by
  have hA0 := freeAddrs_dequeueFree H
  unfold FreeLinked at hl ⊢
  rw [hA0]
  rcases hfr : H.frees with _ | ⟨f, _ | ⟨g, rest⟩⟩
  · intro i hi; simp [dequeueFree, hfr] at hi
  · intro i hi; simp [dequeueFree, hfr] at hi
  · have hD : dequeueFree H = { H with frees := (g :: rest).map (relinkFree f.prev f.next) } := by
      simp [dequeueFree, hfr]
    rw [hD]
    have h := hfr
    intro j hj
    simp only [List.length_map, List.length_cons] at hj
    show (((g :: rest).map (relinkFree f.prev f.next))[j]'(by simp; omega)).prev = _ ∧
      (((g :: rest).map (relinkFree f.prev f.next))[j]'(by simp; omega)).next = _
    -- the old ring's addresses
    have hlen : H.frees.length = rest.length + 2 := by rw [h]; rfl
    have hA : H.freeAddrs.length = rest.length + 2 := by unfold HeapState.freeAddrs; simp [hlen]
    have hAt : H.freeAddrs.tail.length = rest.length + 1 := by simp [hA]
    have hget (i : Nat) (hi : i < H.frees.length) : H.freeAddrs.getD i 0 = H.frees[i].addr := by
      unfold HeapState.freeAddrs; simp [hi]
    -- the head's links: the last member and the second
    obtain ⟨fp, fn⟩ := hl 0 (by rw [hlen]; omega)
    have h0 : H.frees[0]'(by rw [hlen]; omega) = f := by simp [h]
    rw [h0, hlen, show (0 + (rest.length + 2) - 1) % (rest.length + 2) = rest.length + 1 by
      rw [Nat.mod_eq_of_lt (by omega)]; omega] at fp
    rw [h0, hlen, show (0 + 1) % (rest.length + 2) = 1 by rw [Nat.mod_eq_of_lt (by omega)]] at fn
    -- the member at `j + 1`
    have hx : ((g :: rest).map (relinkFree f.prev f.next))[j]'(by simp; omega) =
        relinkFree f.prev f.next (H.frees[j + 1]'(by rw [hlen]; omega)) := by
      simp only [List.getElem_map, h, List.getElem_cons_succ]
    rw [hx]
    obtain ⟨xp, xn⟩ := hl (j + 1) (by rw [hlen]; omega)
    simp only [hlen] at xp xn
    rw [show (j + 1 + (rest.length + 2) - 1) % (rest.length + 2) = j by
      rw [show j + 1 + (rest.length + 2) - 1 = j + (rest.length + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]] at xp
    have xaddr : (H.frees[j + 1]'(by rw [hlen]; omega)).addr = H.freeAddrs.getD (j + 1) 0 :=
      (hget (j + 1) (by rw [hlen]; omega)).symm
    -- distinct addresses
    have dist (a b : Nat) (ha : a < rest.length + 2) (hb : b < rest.length + 2)
        (he : H.freeAddrs.getD a 0 = H.freeAddrs.getD b 0) : a = b := by
      rw [getD_of_lt (by rw [hA]; exact ha), getD_of_lt (by rw [hA]; exact hb)] at he
      exact (hnd.getElem_inj).1 he
    simp only [List.length_map, List.length_cons]
    unfold relinkFree
    constructor
    · -- `prev`
      by_cases hj0 : j = 0
      · subst hj0
        have e : (H.frees[0 + 1]'(by rw [hlen]; omega)).addr = f.next := by
          rw [xaddr, fn]
        simp only [e, ↓reduceIte]
        rw [fp, show (0 + (rest.length + 1) - 1) % (rest.length + 1) = rest.length by
          rw [Nat.mod_eq_of_lt (by omega)]; omega, getD_tail _ (by rw [hA]; omega)]
      · have ne : (H.frees[j + 1]'(by rw [hlen]; omega)).addr ≠ f.next := by
          rw [xaddr, fn]; intro he; exact hj0 (by have := dist _ _ (by omega) (by omega) he; omega)
        simp only [ne, ↓reduceIte]
        split
        · rw [xp, show (j + (rest.length + 1) - 1) % (rest.length + 1) = j - 1 by
            rw [show j + (rest.length + 1) - 1 = (j - 1) + (rest.length + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
            getD_tail _ (by rw [hA]; omega), show j - 1 + 1 = j by omega]
        · rw [xp, show (j + (rest.length + 1) - 1) % (rest.length + 1) = j - 1 by
            rw [show j + (rest.length + 1) - 1 = (j - 1) + (rest.length + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
            getD_tail _ (by rw [hA]; omega), show j - 1 + 1 = j by omega]
    · -- `next`
      by_cases hjl : j = rest.length
      · subst hjl
        have e : (H.frees[rest.length + 1]'(by rw [hlen]; omega)).addr = f.prev := by
          rw [xaddr, fp]
        have e' : ((rest.length + 1) % (rest.length + 1)) = 0 := Nat.mod_self _
        rw [e', getD_tail _ (by rw [hA]; omega)]
        simp only [e, ↓reduceIte]
        rw [← fn]
        split <;> rfl
      · have ne : (H.frees[j + 1]'(by rw [hlen]; omega)).addr ≠ f.prev := by
          rw [xaddr, fp]; intro he; exact hjl (by have := dist _ _ (by omega) (by omega) he; omega)
        simp only [ne, ↓reduceIte]
        split
        · rw [xn, Nat.mod_eq_of_lt (show j + 1 + 1 < rest.length + 2 by omega),
            Nat.mod_eq_of_lt (show j + 1 < rest.length + 1 by omega), getD_tail _ (by rw [hA]; omega)]
        · rw [xn, Nat.mod_eq_of_lt (show j + 1 + 1 < rest.length + 2 by omega),
            Nat.mod_eq_of_lt (show j + 1 < rest.length + 1 by omega), getD_tail _ (by rw [hA]; omega)]


/-- **`HeapWF` with a free ring that lost its head**: the frees' addresses are the old tail, and
the ring is linked. -/
theorem HeapWF.withFreesTail {X : HeapState} (hwf : HeapWF E X) {F : List FreeMeta}
    (haddr : F.map (·.addr) = X.freeAddrs.tail) (hlink : FreeLinked { X with frees := F }) :
    HeapWF E { X with frees := F } := by
  have hl := hwf.layout
  have hsubA : ∀ b, b ∈ ({ X with frees := F } : HeapState).metaAddrs ++
      ({ X with frees := F } : HeapState).freeAddrs → b ∈ X.metaAddrs ++ X.freeAddrs := by
    intro b hb
    change b ∈ X.metaAddrs ++ F.map (·.addr) at hb
    rw [haddr] at hb
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_tail h)
  have hlF : HeapLayout E { X with frees := F } :=
    ⟨hl.areaAligned, hl.areaRegion, fun b hb => hl.issued b (hsubA b hb),
      by
        show (X.metaAddrs ++ F.map (·.addr)).Nodup
        rw [haddr]
        exact hl.metasNodup.sublist (List.Sublist.append_left (List.tail_sublist _) _),
      hl.regionsDisjoint, hl.regionsLow, hl.regionsForeign, hl.regionsCtx, hl.groupZone,
      hl.staticApart⟩
  have hold : ∀ x ∈ F, ∃ y ∈ X.frees, y.addr = x.addr := by
    intro x hx
    have : x.addr ∈ X.freeAddrs.tail := by rw [← haddr]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, hya⟩ := List.mem_map.1 (List.mem_of_mem_tail this)
    exact ⟨y, hy, hya⟩
  have hcases : ∀ f ∈ ({ X with frees := F } : HeapState).fields, f ∈ X.fields ∨
      f ∈ ({ X with frees := F } : HeapState).ctxFields ∨ ∃ x ∈ F, f ∈ HeapState.freeFieldsOf x := by
    intro f hf
    unfold HeapState.fields at hf
    simp only [List.mem_append] at hf
    have toX : ∀ {P : Prop}, (f ∈ X.fields ↔ P) → P → f ∈ X.fields := fun e p => e.2 p
    have eX : f ∈ X.fields ↔ ((((((((f ∈ rodataFields ∨ f ∈ globalFields) ∨ f ∈ X.ctxFields) ∨
        f ∈ X.areaFields) ∨ f ∈ X.metaFields) ∨ f ∈ X.freeMetaFields) ∨ f ∈ X.groupFields) ∨
        f ∈ X.slotFields) ∨ f ∈ X.tailFields) := by
      unfold HeapState.fields; simp only [List.mem_append]
    rcases hf with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact Or.inl (toX eX (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))
    · exact Or.inl (toX eX (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
    · exact Or.inr (Or.inl h)
    · exact Or.inl (toX eX (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    · exact Or.inl (toX eX (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact Or.inr (Or.inr (List.mem_flatMap.1 h))
    · exact Or.inl (toX eX (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (toX eX (Or.inl (Or.inr h)))
    · exact Or.inl (toX eX (Or.inr h))
  have hfreeW : ∀ x ∈ F, ∀ f ∈ HeapState.freeFieldsOf x,
      ∃ r ∈ X.regions, r.kind = .metaArea ∧ Within f.range r.range := by
    intro x hx f hf
    have hxa : x.addr ∈ ({ X with frees := F } : HeapState).metaAddrs ++
        ({ X with frees := F } : HeapState).freeAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem hx)
    obtain ⟨r, hr, hk, hw, -⟩ := hlF.struct_within hxa
    exact ⟨r, hr, hk, Within.trans (freeField_within (hlF.struct_low hxa) hf) hw⟩
  refine ⟨hwf.init, fun h0 => ?_, hl.areaAligned, hl.areaRegion, hwf.areasNodup, hlF.issued,
    hlF.metasNodup, hwf.availCount, hwf.availMeta, hwf.metaOk, hwf.classBounds, hwf.reuseSafe, hwf.groupOk, hwf.slotOk,
    hwf.slotKeys, hwf.ringClass, hwf.ringLinked, hlink, hwf.ringsNodup, hwf.ringTail,
    hwf.ringPartial, hwf.offRing, hwf.reserve, hwf.reserveAligned, hwf.brkOk, hl.regionsDisjoint, hl.regionsLow,
    hl.regionsForeign, hwf.regionsCode, hl.regionsCtx, fun al hal f hf => ?_, hwf.allocsGroup, hl.groupZone, fun x hx f hf => ?_,
    hl.staticApart, hwf.regionsPos, hwf.regionsAboveZero, hwf.regionsBelowTaskSize⟩
  · obtain ⟨ha, hm, hf, hs, hr⟩ := hwf.empty h0
    have hF : F = [] := by
      have : F.map (·.addr) = [] := by rw [haddr]; unfold HeapState.freeAddrs; rw [hf]; rfl
      exact List.map_eq_nil_iff.1 this
    exact ⟨ha, hm, hF, hs, hr⟩
  · rcases hcases f hf with h | h | ⟨x, hx, hfx⟩
    · exact hwf.allocsApart al hal f h
    · have hr : f.range ∈ X.ctxFields.map Field.range := by
        rw [← HeapState.ctxFields_ranges { X with frees := F } X]; exact List.mem_map_of_mem h
      obtain ⟨f0, hf0, hr0⟩ := List.mem_map.1 hr
      rw [← hr0]; exact hwf.allocsApart al hal f0 (HeapState.ctx_mem_fields hf0)
    · obtain ⟨y, hy, hya⟩ := hold x hx
      have hfy : ∃ f0 ∈ HeapState.freeFieldsOf y, f0.range = f.range := by
        unfold HeapState.freeFieldsOf at hfx ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx
        rcases hfx with rfl | rfl
        · exact ⟨_, List.mem_cons_self, by simp [Field.range, hya]⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Field.range, hya]⟩
      obtain ⟨f0, hf0, hr0⟩ := hfy
      rw [← hr0]
      exact hwf.allocsApart al hal f0 (by
        unfold HeapState.fields; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨y, hy, hf0⟩)))))
  · rcases hcases f hf with h | h | ⟨x', hx', hfx⟩
    · exact hwf.headerExcl x hx f h
    · right
      obtain ⟨rg, hrg, -, hwg, -⟩ := Ntf.group_region hl hx
      exact NumDisjoint.within (ctxField_within h) hwg (hl.regionsCtx rg hrg).symm
    · right
      obtain ⟨rg, hrg, ⟨o, hko⟩, hwg, -⟩ := Ntf.group_region hl hx
      obtain ⟨r, hr, hk, hw⟩ := hfreeW x' hx' f hfx
      have hne : r ≠ rg := by intro he; rw [he] at hk; rw [hk] at hko; cases hko
      exact NumDisjoint.within hw hwg (hl.regions_disjoint hr hrg hne)

/-- **The dequeue keeps `HeapWF`.** -/
theorem HeapWF.dequeueFree (hwf : HeapWF E H) : HeapWF E (dequeueFree H) := by
  have hnd : H.freeAddrs.Nodup := (List.nodup_append.1 hwf.metasNodup).2.1
  have hlk := freeLinked_dequeueFree hnd hwf.freeLinked
  have hA := freeAddrs_dequeueFree H
  rw [dequeueFree_eq] at hlk hA ⊢
  exact hwf.withFreesTail hA hlk


/-! ## The dequeue in memory -/

/-- A field apart from four stores holds after them. -/
theorem holds_after4 {m : KernelData} (hinj : AllInjective m) {f : Field} (hf : f.Holds m)
    {a₁ a₂ a₃ a₄ : BitVec 64} {n₁ n₂ n₃ n₄ : Nat} (v₁ : BitVec n₁) (v₂ : BitVec n₂)
    (v₃ : BitVec n₃) (v₄ : BitVec n₄)
    (h₁ : a₁.toNat + n₁ / 8 ≤ Memory.userLimit ∧ NumDisjoint f.range (a₁, n₁ / 8))
    (h₂ : a₂.toNat + n₂ / 8 ≤ Memory.userLimit ∧ NumDisjoint f.range (a₂, n₂ / 8))
    (h₃ : a₃.toNat + n₃ / 8 ≤ Memory.userLimit ∧ NumDisjoint f.range (a₃, n₃ / 8))
    (h₄ : a₄.toNat + n₄ / 8 ≤ Memory.userLimit ∧ NumDisjoint f.range (a₄, n₄ / 8)) :
    f.Holds (memStore (memStore (memStore (memStore m a₁ v₁) a₂ v₂) a₃ v₃) a₄ v₄) := by
  have hk := (((KeptBytes.store m a₁ v₁).trans (KeptBytes.store _ a₂ v₂)).trans
    (KeptBytes.store _ a₃ v₃)).trans (KeptBytes.store _ a₄ v₄)
  refine hf.of_kept hinj hk fun w hw => ?_
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- A field apart from two stores holds after them. -/
theorem holds_after2 {m : KernelData} (hinj : AllInjective m) {f : Field} (hf : f.Holds m)
    {a₁ a₂ : BitVec 64} {n₁ n₂ : Nat} (v₁ : BitVec n₁) (v₂ : BitVec n₂)
    (h₁ : a₁.toNat + n₁ / 8 ≤ Memory.userLimit ∧ NumDisjoint f.range (a₁, n₁ / 8))
    (h₂ : a₂.toNat + n₂ / 8 ≤ Memory.userLimit ∧ NumDisjoint f.range (a₂, n₂ / 8)) :
    f.Holds (memStore (memStore m a₁ v₁) a₂ v₂) := by
  have hk := (KeptBytes.store m a₁ v₁).trans (KeptBytes.store _ a₂ v₂)
  refine hf.of_kept hinj hk fun w hw => ?_
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact h₁
  · exact h₂

/-- **A one-member free ring empties** (b46, b4): `free_meta_head = 0`, the meta's links cleared. -/
theorem HeapMem.dequeueOne {m : KernelData} (hl : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) {f : FreeMeta} (hfr : H.frees = [f]) :
    HeapMem E (memStore (memStore m (ctxAddr + BitVec.ofNat 64 0x10) (0 : BitVec 64)) f.addr
      (0 : BitVec 128)) (dequeueFree H) := by
  have hD : dequeueFree H = { H with frees := [] } := by simp [dequeueFree, hfr]
  rw [hD]
  have hfF : f.addr ∈ H.freeAddrs := by unfold HeapState.freeAddrs; rw [hfr]; exact List.mem_singleton_self _
  have hfA : f.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_right _ hfF
  have hlowF := hl.struct_low hfA
  have c0 := ctxAddr_toNat
  have e10 : (ctxAddr + BitVec.ofNat 64 0x10).toNat = ctxAddr.toNat + 0x10 :=
    toNat_add_small (by rw [c0]; omega)
  have sctx := hl.struct_ctx hfA
  unfold metaBytes at hlowF sctx
  simp only [NumDisjoint, c0, ctxSize] at sctx
  have low10 : (ctxAddr + BitVec.ofNat 64 0x10).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [e10, c0]; unfold Memory.userLimit; omega
  have lowF : f.addr.toNat + 128 / 8 ≤ Memory.userLimit := by omega
  have nmeta : ∀ x ∈ H.metas, x.addr ≠ f.addr := by
    intro x hx hxy
    exact (List.nodup_append.1 hl.metasNodup).2.2 x.addr (List.mem_map_of_mem hx) f.addr hfF hxy
  have apartF : ∀ g ∈ H.coreFields, NumDisjoint g.range (f.addr, metaBytes) := fun g hg =>
    hl.fieldsWithout_apart (List.mem_singleton_self _) hfA
      (HeapState.coreFields_without (fun x hx => by simp only [List.mem_singleton]; exact nmeta x hx) hg)
  refine ⟨fun g hg => ?_, fun r hr hrw => ?_, ?_⟩
  · rcases mem_fields_setFrees hg with h | h | h
    · rcases mem_ctxFields_frees (H := H) (H' := { H with frees := [] }) rfl rfl rfl h with ⟨hc, hd⟩ | rfl
      · refine holds_after2 hinj (hmem.fields g (HeapState.ctx_mem_fields hc)) _ _ ⟨low10, hd⟩ ⟨lowF, ?_⟩
        have := NumDisjoint.within (ctxField_within hc) ⟨Nat.le_refl _, Nat.le_refl _⟩
          (show NumDisjoint (ctxAddr, ctxSize) (f.addr, 16) by
            simp only [NumDisjoint, c0, ctxSize]; omega)
        exact this
      · -- `free_meta_head = 0`
        have hfh : ({ H with frees := [] } : HeapState).freeHead = 0 := rfl
        rw [hfh]
        have hw : Writable E.code m (ctxAddr + BitVec.ofNat 64 0x10) 8 :=
          hmem.ctxRW.2.sub (by rw [e10]; omega) (by rw [e10]; unfold ctxSize; omega)
        show Readable _ (ctxAddr + BitVec.ofNat 64 0x10) 8 ∧
          memLoad _ (ctxAddr + BitVec.ofNat 64 0x10) (8 * 8) = (0 : BitVec 64).setWidth (8 * 8)
        refine ⟨Readable.memStore (Readable.memStore (hmem.ctxRW.1.sub (by rw [e10]; omega)
          (by rw [e10]; unfold ctxSize; omega)) _ _) _ _, ?_⟩
        show memLoad _ (ctxAddr + BitVec.ofNat 64 0x10) 64 = _
        rw [ProvableZdr.Llama2c.load_store_apart (hinj.of_space (space_memStore _ _ _)) rfl low10 lowF
          (by simp only [NumDisjoint, e10, c0]; omega),
          memLoad_memStore_kernel E.code m _ (by decide) (by decide) _ hw]
        rfl
    · exact holds_after2 hinj (hmem.fields g (HeapState.coreFields_fields h)) _ _
        ⟨low10, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
          (show Within (ctxAddr + BitVec.ofNat 64 0x10, 64 / 8) (ctxAddr, ctxSize) by
            simp only [Within, e10, ctxSize]; omega)
          (hl.fieldsWithout_ctx (HeapState.coreFields_without (as := [])
            (fun x _ => List.not_mem_nil) h))⟩
        ⟨lowF, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
          (show Within (f.addr, 128 / 8) (f.addr, metaBytes) by simp only [Within, metaBytes]; omega)
          (apartF g h)⟩
    · simp at h
  · exact ⟨Readable.memStore (Readable.memStore (hmem.rw r hr hrw).1 _ _) _ _,
      Writable.memStore (Writable.memStore (hmem.rw r hr hrw).2 _ _) _ _⟩
  · exact ⟨Readable.memStore (Readable.memStore hmem.ctxRW.1 _ _) _ _,
      Writable.memStore (Writable.memStore hmem.ctxRW.2 _ _) _ _⟩


theorem relinkFree_prev (pv nx : BitVec 64) (y : FreeMeta) :
    (relinkFree pv nx y).prev = if y.addr = nx then pv else y.prev := by
  unfold relinkFree; split <;> split <;> rfl

theorem relinkFree_next (pv nx : BitVec 64) (y : FreeMeta) :
    (relinkFree pv nx y).next = if y.addr = pv then nx else y.next := by
  unfold relinkFree; split <;> split <;> simp_all

/-- The head's links in a ring of two or more: the last member and the second. -/
theorem head_links (hl : HeapLayout E H) (hlk : FreeLinked H) {f g : FreeMeta} {rest : List FreeMeta}
    (hfr : H.frees = f :: g :: rest) :
    f.next = g.addr ∧ f.prev ∈ H.freeAddrs ∧ f.prev ≠ f.addr ∧ g.addr ≠ f.addr ∧
      (∀ y ∈ g :: rest, y.addr ≠ f.addr) := by
  have hnd : H.freeAddrs.Nodup := (List.nodup_append.1 hl.metasNodup).2.1
  have hlen : H.frees.length = rest.length + 2 := by rw [hfr]; rfl
  have hA : H.freeAddrs.length = rest.length + 2 := by unfold HeapState.freeAddrs; simp [hlen]
  obtain ⟨fp, fn⟩ := hlk 0 (by rw [hlen]; omega)
  have h0 : H.frees[0]'(by rw [hlen]; omega) = f := by simp [hfr]
  rw [h0] at fp fn
  simp only [hlen] at fp fn
  rw [show (0 + (rest.length + 2) - 1) % (rest.length + 2) = rest.length + 1 by
    rw [Nat.mod_eq_of_lt (by omega)]; omega] at fp
  rw [show (0 + 1) % (rest.length + 2) = 1 by rw [Nat.mod_eq_of_lt (by omega)]] at fn
  have eA : H.freeAddrs = f.addr :: g.addr :: rest.map (·.addr) := by
    unfold HeapState.freeAddrs; rw [hfr]; rfl
  have hnd' := hnd
  rw [eA] at hnd'
  have fnot : f.addr ∉ g.addr :: rest.map (·.addr) := (List.nodup_cons.1 hnd').1
  refine ⟨by rw [fn, eA]; rfl, ?_, ?_, fun h => fnot (h ▸ List.mem_cons_self), fun y hy h => fnot ?_⟩
  · rw [fp, getD_of_lt (by rw [hA]; omega)]; exact List.getElem_mem _
  · rw [fp, getD_of_lt (by rw [hA]; omega)]
    intro h
    have h' : H.freeAddrs[rest.length + 1]'(by rw [hA]; omega) = H.freeAddrs[0]'(by rw [hA]; omega) := by
      rw [h]; simp [eA]
    have := (hnd.getElem_inj).1 h'
    omega
  · rw [← h]; exact List.mem_map_of_mem hy

/-- **The head leaves a ring of two or more** (b3, b45, b4): `m->prev->next = m->next`,
`m->next->prev = m->prev`, `free_meta_head = m->next`, the meta's links cleared. -/
theorem HeapMem.dequeueTwo {m : KernelData} (hl : HeapLayout E H) (hmem : HeapMem E m H)
    (hinj : AllInjective m) (hlk : FreeLinked H) {f g : FreeMeta} {rest : List FreeMeta}
    (hfr : H.frees = f :: g :: rest) :
    HeapMem E (memStore (memStore (memStore (memStore m (f.prev + 8) f.next) f.next f.prev)
      (ctxAddr + BitVec.ofNat 64 0x10) f.next) f.addr (0 : BitVec 128)) (dequeueFree H) := by
  obtain ⟨hng, hpF, hpf, hgf, hyf⟩ := head_links hl hlk hfr
  have hD : dequeueFree H = { H with frees := (g :: rest).map (relinkFree f.prev f.next) } := by
    simp [dequeueFree, hfr]
  rw [hD]
  have hfF : f.addr ∈ H.freeAddrs := by unfold HeapState.freeAddrs; rw [hfr]; exact List.mem_cons_self
  have hgF : g.addr ∈ H.freeAddrs := by
    unfold HeapState.freeAddrs; rw [hfr]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mA : ∀ {a}, a ∈ H.freeAddrs → a ∈ H.metaAddrs ++ H.freeAddrs := fun h => List.mem_append_right _ h
  have hnF : f.next ∈ H.freeAddrs := hng ▸ hgF
  have hnf : f.next ≠ f.addr := hng ▸ hgf
  -- names and arithmetic
  generalize hP : f.prev = pv at *
  generalize hN : f.next = nx at *
  have c0 := ctxAddr_toNat
  have e10 : (ctxAddr + BitVec.ofNat 64 0x10).toNat = ctxAddr.toNat + 0x10 :=
    toNat_add_small (by rw [c0]; omega)
  have lowP := hl.struct_low (mA hpF)
  have lowN := hl.struct_low (mA hnF)
  have lowF := hl.struct_low (mA hfF)
  have cP := hl.struct_ctx (mA hpF)
  have cN := hl.struct_ctx (mA hnF)
  have cF := hl.struct_ctx (mA hfF)
  have dPF := hl.structs_disjoint (mA hpF) (mA hfF) hpf
  have dNF := hl.structs_disjoint (mA hnF) (mA hfF) hnf
  unfold metaBytes at lowP lowN lowF cP cN cF dPF dNF
  simp only [NumDisjoint, c0, ctxSize] at cP cN cF dPF dNF
  have eP : (pv + 8).toNat = pv.toNat + 8 := toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
  have low10 : (ctxAddr + BitVec.ofNat 64 0x10).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [e10, c0]; unfold Memory.userLimit; omega
  obtain ⟨-, wP⟩ := HeapInv.struct_writable hl hmem (mA hpF)
  obtain ⟨-, wN⟩ := HeapInv.struct_writable hl hmem (mA hnF)
  have wP8 : Writable E.code m (pv + 8) 8 := wP.sub (by rw [eP]; omega) (by rw [eP]; unfold metaBytes; omega)
  have wN8 : Writable E.code m nx 8 := wN.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  have w10 : Writable E.code m (ctxAddr + BitVec.ofNat 64 0x10) 8 :=
    hmem.ctxRW.2.sub (by rw [e10]; omega) (by rw [e10]; unfold ctxSize; omega)
  -- the memories
  let m₁ := memStore m (pv + 8) nx
  let m₂ := memStore m₁ nx pv
  let m₃ := memStore m₂ (ctxAddr + BitVec.ofNat 64 0x10) nx
  have s₁ : Memory.space m₁ = Memory.space m := space_memStore _ _ _
  have s₂ : Memory.space m₂ = Memory.space m := (space_memStore _ _ _).trans s₁
  have s₃ : Memory.space m₃ = Memory.space m := (space_memStore _ _ _).trans s₂
  have lsa := fun (mm : KernelData) (hs : Memory.space mm = Memory.space m) (x y : BitVec 64) {k : Nat} (v : BitVec k)
      (hx : x.toNat + 64 / 8 ≤ Memory.userLimit) (hy : y.toNat + k / 8 ≤ Memory.userLimit)
      (hd : NumDisjoint (x, 64 / 8) (y, k / 8)) =>
    (ProvableZdr.Llama2c.load_store_apart hinj hs hx hy hd : memLoad (memStore mm y v) x 64 = memLoad mm x 64)
  -- every other field of the heap is apart from the four stores
  have nmeta : ∀ y ∈ H.freeAddrs, ∀ x ∈ H.metas, x.addr ≠ y := by
    intro y hy x hx hxy
    exact (List.nodup_append.1 hl.metasNodup).2.2 x.addr (List.mem_map_of_mem hx) y hy hxy
  have apartS : ∀ {y : BitVec 64}, y ∈ H.freeAddrs → ∀ f ∈ H.coreFields,
      NumDisjoint f.range (y, metaBytes) := fun {y} hy f hf =>
    hl.fieldsWithout_apart (List.mem_singleton_self y) (mA hy)
      (HeapState.coreFields_without (fun x hx => by
        simp only [List.mem_singleton]; exact nmeta y hy x hx) hf)
  refine ⟨fun k hk => ?_, fun r hr hrw => ?_, ?_⟩
  · rcases mem_fields_setFrees hk with h | h | h
    · rcases mem_ctxFields_frees (H := H)
          (H' := { H with frees := (g :: rest).map (relinkFree pv nx) }) rfl rfl rfl h with ⟨hc, hd⟩ | rfl
      · have wc := ctxField_within hc
        obtain ⟨wc1, wc2⟩ := wc
        refine holds_after4 hinj (hmem.fields k (HeapState.ctx_mem_fields hc)) _ _ _ _
          ⟨by rw [eP]; omega, ?_⟩ ⟨by omega, ?_⟩ ⟨low10, hd⟩ ⟨by omega, ?_⟩ <;>
          simp only [NumDisjoint, Field.range, eP, c0, ctxSize] at wc1 wc2 ⊢ <;> omega
      · have hfh : ({ H with frees := (g :: rest).map (relinkFree pv nx) } : HeapState).freeHead = nx := by
          unfold HeapState.freeHead HeapState.freeAddrs
          simp [relinkFree_addr, hng]
        rw [hfh]
        show Readable _ (ctxAddr + BitVec.ofNat 64 0x10) 8 ∧
          memLoad _ (ctxAddr + BitVec.ofNat 64 0x10) (8 * 8) = nx.setWidth (8 * 8)
        refine ⟨Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
          (hmem.ctxRW.1.sub (by rw [e10]; omega) (by rw [e10]; unfold ctxSize; omega)) _ _) _ _) _ _) _ _, ?_⟩
        show memLoad _ (ctxAddr + BitVec.ofNat 64 0x10) 64 = _
        rw [lsa m₃ s₃ _ _ (0 : BitVec 128) low10 (by omega) (by simp only [NumDisjoint, e10, c0]; omega),
          memLoad_memStore_kernel E.code m₂ _ (by decide) (by decide) _
            ((w10.memStore _ _).memStore _ _)]
        exact (BitVec.setWidth_eq _).symm
    · have wK := apartS hpF k h
      have wK2 := apartS hnF k h
      have wK3 := apartS hfF k h
      have wKc := hl.fieldsWithout_ctx (HeapState.coreFields_without (as := []) (fun x _ => List.not_mem_nil) h)
      refine holds_after4 hinj (hmem.fields k (HeapState.coreFields_fields h)) _ _ _ _
        ⟨by rw [eP]; omega, ?_⟩ ⟨by omega, ?_⟩ ⟨low10, ?_⟩ ⟨by omega, ?_⟩ <;>
        simp only [NumDisjoint, Field.range, metaBytes, eP, e10, c0, ctxSize] at wK wK2 wK3 wKc ⊢ <;> omega
    · obtain ⟨x', hx', hkx⟩ := List.mem_flatMap.1 h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
      have hyH : y ∈ H.frees := by rw [hfr]; exact List.mem_cons_of_mem _ hy
      have hyF : y.addr ∈ H.freeAddrs := List.mem_map_of_mem hyH
      have hyfa := hyf y hy
      have lowY := hl.struct_low (mA hyF)
      have cY := hl.struct_ctx (mA hyF)
      have dYF := hl.structs_disjoint (mA hyF) (mA hfF) hyfa
      unfold metaBytes at lowY cY dYF
      simp only [NumDisjoint, c0, ctxSize] at cY dYF
      have eY : (y.addr + 8).toNat = y.addr.toNat + 8 :=
        toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
      have dYP : y.addr = pv ∨ (y.addr.toNat + 40 ≤ pv.toNat ∨ pv.toNat + 40 ≤ y.addr.toNat) := by
        by_cases e : y.addr = pv
        · exact .inl e
        · have := hl.structs_disjoint (mA hyF) (mA hpF) e
          unfold metaBytes NumDisjoint at this; exact .inr this
      have dYN : y.addr = nx ∨ (y.addr.toNat + 40 ≤ nx.toNat ∨ nx.toNat + 40 ≤ y.addr.toNat) := by
        by_cases e : y.addr = nx
        · exact .inl e
        · have := hl.structs_disjoint (mA hyF) (mA hnF) e
          unfold metaBytes NumDisjoint at this; exact .inr this
      have yp : (⟨y.addr, 8, y.prev⟩ : Field).Holds m := hmem.fields _ (by
        unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨y, hyH, by
          simp [HeapState.freeFieldsOf]⟩)))))
      have yn : (⟨y.addr + 8, 8, y.next⟩ : Field).Holds m := hmem.fields _ (by
        unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨y, hyH, by
          simp [HeapState.freeFieldsOf]⟩)))))
      simp only [HeapState.freeFieldsOf, List.mem_cons, List.not_mem_nil, or_false,
        relinkFree_addr, relinkFree_prev, relinkFree_next] at hkx
      rcases hkx with rfl | rfl
      · -- the `prev` field
        by_cases hyn : y.addr = nx
        · simp only [hyn, ↓reduceIte]
          show Readable _ nx 8 ∧ memLoad _ nx (8 * 8) = pv.setWidth (8 * 8)
          refine ⟨Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
            (hyn ▸ yp.1) _ _) _ _) _ _) _ _, ?_⟩
          show memLoad _ nx 64 = _
          rw [lsa m₃ s₃ _ _ (0 : BitVec 128) (by omega) (by omega) (by
              simp only [NumDisjoint]; rw [hyn] at dYF; omega),
            lsa m₂ s₂ _ _ nx (by omega) low10 (by simp only [NumDisjoint, e10, c0]; omega),
            memLoad_memStore_kernel E.code m₁ _ (by decide) (by decide) _ (wN8.memStore _ _)]
          exact (BitVec.setWidth_eq _).symm
        · simp only [hyn, ↓reduceIte]
          refine holds_after4 hinj yp _ _ _ _ ⟨by rw [eP]; omega, ?_⟩ ⟨by omega, ?_⟩ ⟨low10, ?_⟩
            ⟨by omega, ?_⟩ <;> simp only [NumDisjoint, Field.range, eP, e10, c0] <;>
            first
            | omega
            | (rcases dYP with e | e
               · rw [e]; omega
               · omega)
            | (rcases dYN with e | e
               · exact absurd e hyn
               · omega)
      · -- the `next` field
        by_cases hyp : y.addr = pv
        · simp only [hyp, ↓reduceIte]
          show Readable _ (pv + 8) 8 ∧ memLoad _ (pv + 8) (8 * 8) = nx.setWidth (8 * 8)
          refine ⟨Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
            (hyp ▸ yn.1) _ _) _ _) _ _) _ _, ?_⟩
          show memLoad _ (pv + 8) 64 = _
          have dPN : NumDisjoint (pv + 8, 8) (nx, 8) := by
            simp only [NumDisjoint, eP]
            rcases dYN with e | e
            · rw [← e, ← hyp]; omega
            · rw [hyp] at e; omega
          rw [lsa m₃ s₃ _ _ (0 : BitVec 128) (by rw [eP]; omega) (by omega) (by
              simp only [NumDisjoint, eP]; rw [hyp] at dYF; omega),
            lsa m₂ s₂ _ _ nx (by rw [eP]; omega) low10 (by simp only [NumDisjoint, e10, eP, c0]; omega),
            lsa m₁ s₁ _ _ pv (by rw [eP]; omega) (by omega) dPN,
            memLoad_memStore_kernel E.code m _ (by decide) (by decide) _ wP8]
          exact (BitVec.setWidth_eq _).symm
        · simp only [hyp, ↓reduceIte]
          refine holds_after4 hinj yn _ _ _ _ ⟨by rw [eP]; omega, ?_⟩ ⟨by omega, ?_⟩ ⟨low10, ?_⟩
            ⟨by omega, ?_⟩ <;> simp only [NumDisjoint, Field.range, eP, eY, e10, c0] <;>
            first
            | omega
            | (rcases dYP with e | e
               · exact absurd e hyp
               · omega)
            | (rcases dYN with e | e
               · rw [e]; omega
               · omega)
  · exact ⟨Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
      (hmem.rw r hr hrw).1 _ _) _ _) _ _) _ _,
      Writable.memStore (Writable.memStore (Writable.memStore (Writable.memStore
        (hmem.rw r hr hrw).2 _ _) _ _) _ _) _ _⟩
  · exact ⟨Readable.memStore (Readable.memStore (Readable.memStore (Readable.memStore
      hmem.ctxRW.1 _ _) _ _) _ _) _ _,
      Writable.memStore (Writable.memStore (Writable.memStore (Writable.memStore
        hmem.ctxRW.2 _ _) _ _) _ _) _ _⟩

end ProvableZdr.Mallocng
