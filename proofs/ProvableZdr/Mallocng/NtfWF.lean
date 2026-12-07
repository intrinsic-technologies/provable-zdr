import ProvableZdr.Mallocng.NtfMain

/-!
# Every outcome of `nontrivial_free` is well formed

`NtfRel.wf`: from `HeapWF E H` and `nontrivial_free`'s precondition, every `H'` with
`NtfRel H g idx H' mi` is `HeapWF E H'`. The callers (`free`) re-establish `HeapInv` with it.
The pieces: `free_meta`'s queueing at the free ring's tail (`HeapWF.freeQueue`), `a_or`
(`HeapWF.orMeta`) and the re-queue at the active ring's tail (`HeapWF.requeue`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

theorem freeAddrs_freeQueue (H : HeapState) (a : BitVec 64) :
    (freeQueue H a).freeAddrs = H.freeAddrs ++ [a] := by
  unfold freeQueue
  split
  · next h => unfold HeapState.freeAddrs; simp [h]
  · next f fs h =>
    unfold HeapState.freeAddrs
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    rw [h]; apply List.map_congr_left; intro x _
    simp only [Function.comp]; split <;> split <;> rfl

theorem getD_snoc_lt (A : List (BitVec 64)) (a : BitVec 64) {j : Nat} (hj : j < A.length) :
    (A ++ [a]).getD j 0 = A.getD j 0 := by
  rw [getD_of_lt (by simp; omega), getD_of_lt hj, List.getElem_append_left hj]

theorem getD_snoc_eq (A : List (BitVec 64)) (a : BitVec 64) : (A ++ [a]).getD A.length 0 = a := by
  rw [getD_of_lt (by simp)]; simp

/-- The free ring's cyclic links. -/
def FreeLinked (H : HeapState) : Prop :=
  ∀ i (hi : i < H.frees.length),
    H.frees[i].prev = H.freeAddrs.getD ((i + H.frees.length - 1) % H.frees.length) 0 ∧
    H.frees[i].next = H.freeAddrs.getD ((i + 1) % H.frees.length) 0

theorem mod_pred_succ {i n : Nat} (h1 : 1 ≤ i) (h2 : i < n) :
    (i + n - 1) % n = i - 1 ∧ (i + (n + 1) - 1) % (n + 1) = i - 1 := by
  constructor
  · rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show i + (n + 1) - 1 = (i - 1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- **`free_meta`'s queueing keeps the free ring linked.** -/
theorem freeLinked_freeQueue (hnd : H.freeAddrs.Nodup) (hl : FreeLinked H) (a : BitVec 64) :
    FreeLinked (freeQueue H a) := by
  have hA := freeAddrs_freeQueue H a
  unfold FreeLinked at hl ⊢
  rw [hA]
  intro i hi
  cases hH : H.frees with
  | nil =>
    have hfr : (freeQueue H a).frees = [⟨a, a, a⟩] := by unfold freeQueue; rw [hH]
    have hA0 : H.freeAddrs = [] := by unfold HeapState.freeAddrs; rw [hH]; rfl
    simp only [hfr, List.length_singleton] at hi ⊢
    have : i = 0 := by omega
    subst this
    simp [hA0]
  | cons f fs =>
    have hn : H.frees.length = fs.length + 1 := by rw [hH]; rfl
    have hAl : H.freeAddrs.length = fs.length + 1 := by unfold HeapState.freeAddrs; simp [hn]
    set_option linter.unusedVariables false in
    have hfr : (freeQueue H a).frees = (H.frees.map fun x =>
        let x₁ := if x.addr = H.freeAddrs.getLastD 0 then { x with next := a } else x
        if x.addr = f.addr then { x₁ with prev := a } else x₁) ++
        [⟨a, H.freeAddrs.getLastD 0, f.addr⟩] := by
      unfold freeQueue; rw [hH]
    have hAi : ∀ j (hj : j < H.frees.length), H.freeAddrs[j]'(by unfold HeapState.freeAddrs; simpa using hj) =
        H.frees[j].addr := fun j hj => by unfold HeapState.freeAddrs; simp
    have hlast : H.freeAddrs.getLastD 0 = H.freeAddrs.getD fs.length 0 := by
      rw [Ntf.getLastD_eq_getD (by unfold HeapState.freeAddrs; rw [hH]; simp), hAl]; rfl
    have hhead : f.addr = H.freeAddrs.getD 0 0 := by
      unfold HeapState.freeAddrs; rw [hH]; rfl
    -- `x.addr = last` / `x.addr = head` pick out the last / first index
    have isLast : ∀ j (hj : j < H.frees.length), H.frees[j].addr = H.freeAddrs.getLastD 0 ↔ j = fs.length := by
      intro j hj
      rw [hlast, getD_of_lt (by omega), ← hAi j hj]
      constructor
      · intro he; exact nodup_getElem_inj hnd (by omega) (by omega) he
      · intro he; subst he; rfl
    have isHead : ∀ j (hj : j < H.frees.length), H.frees[j].addr = f.addr ↔ j = 0 := by
      intro j hj
      rw [hhead, getD_of_lt (by omega), ← hAi j hj]
      constructor
      · intro he; exact nodup_getElem_inj hnd (by omega) (by omega) he
      · intro he; subst he; rfl
    generalize hF : (freeQueue H a).frees = F at hi ⊢
    rw [hfr] at hF; subst hF
    simp only [List.length_append, List.length_map, List.length_singleton] at hi ⊢
    rw [hn] at hi ⊢
    by_cases hin : i < H.frees.length
    · rw [List.getElem_append_left (by simpa using hin), List.getElem_map]
      obtain ⟨hp, hx⟩ := hl i hin
      rw [hn] at hp hx
      constructor
      · by_cases h0 : i = 0
        · subst h0
          simp only [(isHead 0 hin).2 rfl, ↓reduceIte]
          rw [show 0 + (fs.length + 1 + 1) - 1 = H.freeAddrs.length by omega, Nat.mod_eq_of_lt (by omega),
            getD_snoc_eq]
        · have hne : ¬ H.frees[i].addr = f.addr := fun he => h0 ((isHead i hin).1 he)
          simp only [hne, ↓reduceIte]
          have hp' : (if H.frees[i].addr = H.freeAddrs.getLastD 0 then
              { H.frees[i] with next := a } else H.frees[i]).prev = H.frees[i].prev := by
            split <;> rfl
          rw [hp', hp, (mod_pred_succ (by omega) (by omega)).1, (mod_pred_succ (by omega) (by omega)).2,
            getD_snoc_lt _ _ (by omega)]
      · have hnx : (let x₁ := if H.frees[i].addr = H.freeAddrs.getLastD 0 then
              { H.frees[i] with next := a } else H.frees[i]
            if H.frees[i].addr = f.addr then { x₁ with prev := a } else x₁).next =
            (if H.frees[i].addr = H.freeAddrs.getLastD 0 then a else H.frees[i].next) := by
          dsimp only; split <;> split <;> rfl
        rw [hnx]
        by_cases hL : i = fs.length
        · rw [ite_eq_left ((isLast i hin).2 hL), hL, Nat.mod_eq_of_lt (by omega),
            show fs.length + 1 = H.freeAddrs.length by omega, getD_snoc_eq]
        · rw [ite_eq_right (fun he => hL ((isLast i hin).1 he)), hx, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), getD_snoc_lt _ _ (by omega)]
    · have hi' : i = H.frees.length := by omega
      subst hi'
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero]
      constructor
      · rw [hlast, show H.frees.length + (fs.length + 1 + 1) - 1 = (fs.length) + (fs.length + 1 + 1) by
          omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), getD_snoc_lt _ _ (by omega)]
      · rw [hhead, hn, Nat.mod_self, getD_snoc_lt _ _ (by omega)]

theorem freeQueue_eq (X : HeapState) (a : BitVec 64) :
    freeQueue X a = { X with frees := (freeQueue X a).frees } := by
  unfold freeQueue; split <;> rfl

/-- **`HeapWF` with a longer free ring**: the frees are the old ones (links changed) and one more
meta at `a`, issued, unused, and apart from every live allocation. -/
theorem HeapWF.withFrees {X : HeapState} (hwf : HeapWF E X) {a : BitVec 64} {F : List FreeMeta}
    (haddr : F.map (·.addr) = X.freeAddrs ++ [a])
    (hlink : FreeLinked { X with frees := F }) (hiss : X.Issued a)
    (hnot : a ∉ X.metaAddrs ++ X.freeAddrs)
    (hall : ∀ al ∈ X.allocs, NumDisjoint al (a, 8) ∧ NumDisjoint al (a + 8, 8)) :
    HeapWF E { X with frees := F } := by
  have hl := hwf.layout
  have hlQ : HeapLayout E (freeQueue X a) := hl.queueFree hiss hnot
  -- the layout of `{X with frees := F}` (same addresses as `freeQueue X a`)
  have hadQ : ∀ b, b ∈ ({ X with frees := F } : HeapState).metaAddrs ++
      ({ X with frees := F } : HeapState).freeAddrs ↔ b ∈ X.metaAddrs ++ X.freeAddrs ++ [a] := by
    intro b
    show b ∈ X.metaAddrs ++ F.map (·.addr) ↔ _
    rw [haddr, List.append_assoc]
  have hlF : HeapLayout E { X with frees := F } :=
    ⟨hl.areaAligned, hl.areaRegion,
      fun b hb => by
        have := (hadQ b).1 hb
        rcases List.mem_append.1 this with h | h
        · exact hl.issued b h
        · rw [List.mem_singleton.1 h]; exact hiss,
      by
        show (X.metaAddrs ++ F.map (·.addr)).Nodup
        rw [haddr, ← List.append_assoc]
        exact List.nodup_append.2 ⟨hl.metasNodup, by simp, fun x hx y hy hxy => by
          rw [List.mem_singleton.1 hy] at hxy; exact hnot (hxy ▸ hx)⟩,
      hl.regionsDisjoint, hl.regionsLow, hl.regionsForeign, hl.regionsCtx, hl.groupZone,
      hl.staticApart⟩
  -- every free meta of `F` is an old one or the one at `a`
  have hold : ∀ x ∈ F, x.addr = a ∨ ∃ y ∈ X.frees, y.addr = x.addr := by
    intro x hx
    have : x.addr ∈ X.freeAddrs ++ [a] := by rw [← haddr]; exact List.mem_map_of_mem hx
    rcases List.mem_append.1 this with h | h
    · obtain ⟨y, hy, hya⟩ := List.mem_map.1 h; exact Or.inr ⟨y, hy, hya⟩
    · exact Or.inl (List.mem_singleton.1 h)
  -- the fields of `{X with frees := F}`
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
  · -- before the first `alloc_meta` there is no meta slot to queue
    obtain ⟨A, hA, -⟩ := hiss
    rw [(hwf.empty h0).1] at hA; cases hA
  · rcases hcases f hf with h | h | ⟨x, hx, hfx⟩
    · exact hwf.allocsApart al hal f h
    · have hr : f.range ∈ X.ctxFields.map Field.range := by
        rw [← HeapState.ctxFields_ranges { X with frees := F } X]; exact List.mem_map_of_mem h
      obtain ⟨f0, hf0, hr0⟩ := List.mem_map.1 hr
      rw [← hr0]; exact hwf.allocsApart al hal f0 (HeapState.ctx_mem_fields hf0)
    · rcases hold x hx with hxa | ⟨y, hy, hya⟩
      · unfold HeapState.freeFieldsOf at hfx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx
        rcases hfx with rfl | rfl
        · simp only [Field.range, hxa]; exact (hall al hal).1
        · simp only [Field.range, hxa]; exact (hall al hal).2
      · have hfy : ∃ f0 ∈ HeapState.freeFieldsOf y, f0.range = f.range := by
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

/-- **`free_meta`'s queueing keeps `HeapWF`.** -/
theorem HeapWF.freeQueue {X : HeapState} (hwf : HeapWF E X) {a : BitVec 64} (hiss : X.Issued a)
    (hnot : a ∉ X.metaAddrs ++ X.freeAddrs)
    (hall : ∀ al ∈ X.allocs, NumDisjoint al (a, 8) ∧ NumDisjoint al (a + 8, 8)) :
    HeapWF E (freeQueue X a) := by
  have hnd : X.freeAddrs.Nodup := (List.nodup_append.1 hwf.metasNodup).2.1
  rw [freeQueue_eq]
  exact hwf.withFrees (freeAddrs_freeQueue X a) (freeLinked_freeQueue hnd hwf.freeLinked a) hiss hnot
    hall

/-- A meta's links are apart from every live allocation. -/
theorem allocs_apart_links (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) :
    ∀ al ∈ H.allocs, NumDisjoint al (g.addr, 8) ∧ NumDisjoint al (g.addr + 8, 8) := fun al hal =>
  ⟨hwf.allocsApart al hal ⟨g.addr, 8, g.prev⟩ (HeapState.mem_fields_meta hg (by simp [HeapState.metaFieldsOf])),
    hwf.allocsApart al hal ⟨g.addr + 8, 8, g.next⟩
      (HeapState.mem_fields_meta hg (by simp [HeapState.metaFieldsOf]))⟩

/-! ## `a_or` -/

theorem selfMask_toNat {idx : Nat} (h : idx < 32) : (selfMask idx).toNat = 2 ^ idx := by
  have e : (selfMask idx).toNat = (1 <<< idx) % 2 ^ 32 := by unfold selfMask; simp
  rw [e, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

theorem masks_in_iff (x : BitVec 32) (l : Nat) :
    x.toNat &&& (2 ^ (l + 1) - 1) = x.toNat ↔ x.toNat < 2 ^ (l + 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro h; exact Nat.mod_eq_of_lt h

/-- `a_or` keeps the masks well formed: the freed slot was neither available nor freed. -/
theorem MasksOk.orSelf {g : Meta} (hm : g.MasksOk) {idx : Nat} (hidx : idx ≤ g.lastIdx)
    (hl : g.lastIdx < 32) (hav : g.avail.getLsbD idx = false) :
    ({ g with freed := g.freed ||| selfMask idx } : Meta).MasksOk := by
  have hidx32 : idx < 32 := by omega
  refine ⟨?_, hm.availIn, ?_, hm.availActive, fun i h1 h2 => ?_, hm.activeLe, hm.classZeroFull⟩
  · show g.avail &&& (g.freed ||| selfMask idx) = 0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hd := congrArg (fun x => x.getLsbD i) hm.disjoint
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hd ⊢
    rw [Ntf.selfMask_bit hidx32]
    by_cases hii : i = idx
    · subst hii; simp [hav]
    · simp only [hii, decide_false, Bool.or_false]; exact hd
  · show (g.freed ||| selfMask idx).toNat &&& g.allMask = (g.freed ||| selfMask idx).toNat
    unfold Meta.allMask
    rw [masks_in_iff]
    have hf := hm.freedIn; unfold Meta.allMask at hf; rw [masks_in_iff] at hf
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow hf (by rw [selfMask_toNat hidx32]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  · show (g.freed ||| selfMask idx).getLsbD i = true
    rw [BitVec.getLsbD_or, hm.inactiveFreed i h1 h2]; rfl

section Upd

variable {Φ : Meta → Meta} (hΦ : ∀ x, SameShape x (Φ x))
include hΦ

theorem groupOk_upd (hwf : HeapWF E H) {x : Meta} (hx : x ∈ (H.updMetas Φ).metas) :
    x.group.toNat % 16 = 0 ∧
    (x.maplen ≠ 0 → (∃ prov, ⟨x.group, x.maplen * 4096, prov, .group x.addr⟩ ∈ H.regions) ∧
      x.group.toNat % 4096 = 0 ∧ 16 + x.stride * (x.lastIdx + 1) ≤ x.maplen * 4096) ∧
    (x.maplen = 0 → ∃ s ∈ H.slots, s.occ = .group x.addr ∧ s.ptr = x.group ∧
      ∃ p ∈ (H.updMetas Φ).metas, p.addr = s.owner ∧ x.sc < p.sc ∧
        16 * s.offset + 16 + x.stride * (x.lastIdx + 1) ≤ p.stride * (s.idx + 1)) := by
  obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
  have hs := hΦ x0
  obtain ⟨hal, hmap, hnest⟩ := hwf.groupOk x0 hx0
  refine ⟨by rw [hs.group]; exact hal, fun hm => ?_, fun hm => ?_⟩
  · rw [hs.maplen] at hm
    obtain ⟨⟨prov, hpr⟩, h2, h3⟩ := hmap hm
    exact ⟨⟨prov, by rw [hs.group, hs.maplen, hs.addr]; exact hpr⟩, by rw [hs.group]; exact h2,
      by rw [hs.stride, hs.lastIdx, hs.maplen]; exact h3⟩
  · rw [hs.maplen] at hm
    obtain ⟨sl, hsl, hocc, hptr, p, hp, hpo, hsc, hfit⟩ := hnest hm
    exact ⟨sl, hsl, by rw [hocc, hs.addr], by rw [hptr, hs.group], Φ p, List.mem_map_of_mem hp,
      by rw [(hΦ p).addr]; exact hpo, by rw [hs.sc, (hΦ p).sc]; exact hsc,
      by rw [hs.stride, hs.lastIdx, (hΦ p).stride]; exact hfit⟩

theorem ringPartial_upd (hwf : HeapWF E H) (sc : Nat) :
    ((H.rings sc).filter fun a =>
      (H.updMetas Φ).metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx)).length ≤ 1 := by
  have e : ∀ a, ((H.updMetas Φ).metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx)) =
      (H.metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx)) := by
    intro a
    show (H.metas.map Φ).any _ = _
    rw [List.any_map]
    congr 1; funext x
    simp only [Function.comp, (hΦ x).addr, (hΦ x).activeIdx, (hΦ x).lastIdx]
  simp only [e]; exact hwf.ringPartial sc

theorem ringClass_upd (hwf : HeapWF E H) (sc : Nat) (a : BitVec 64) (ha : a ∈ H.rings sc) :
    sc < 48 ∧ ∃ x ∈ (H.updMetas Φ).metas, x.addr = a ∧ x.sc = sc := by
  obtain ⟨h1, x0, hx0, hxa, hxs⟩ := hwf.ringClass sc a ha
  exact ⟨h1, Φ x0, List.mem_map_of_mem hx0, by rw [(hΦ x0).addr]; exact hxa,
    by rw [(hΦ x0).sc]; exact hxs⟩

end Upd

/-- **`a_or` keeps `HeapWF`** (`g` on its ring, slot `idx` in transit). -/
theorem HeapWF.orMeta (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) {idx : Nat}
    (hidx : idx ≤ g.lastIdx) (hav : g.avail.getLsbD idx = false) (hfr : g.freed.getLsbD idx = false)
    (htr : ∀ s ∈ H.slots, s.owner = g.addr → s.idx ≠ idx) (hon : g.addr ∈ H.ringed) (capacity : 16 * sizeClass g.sc ≤ g.stride) :
    HeapWF E (H.updMetas (orMeta g idx)) := by
  have hl := hwf.layout
  have hΦ := orMeta_shape g idx
  have hlU := hl.updMetas hΦ
  have hlast : g.lastIdx < 32 := (hwf.metaOk g hg).1
  have hidx32 : idx < 32 := by omega
  -- the metas after `a_or`
  have hcase : ∀ x0 ∈ H.metas, (x0 = g ∧ Mallocng.orMeta g idx x0 = { g with freed := g.freed ||| selfMask idx }) ∨
      (x0.addr ≠ g.addr ∧ Mallocng.orMeta g idx x0 = x0) := by
    intro x0 hx0
    by_cases h : x0.addr = g.addr
    · have := hl.meta_unique hg hx0 h; subst this
      exact Or.inl ⟨rfl, by unfold Mallocng.orMeta; rw [ite_eq_left rfl]⟩
    · exact Or.inr ⟨h, by unfold Mallocng.orMeta; rw [ite_eq_right h]⟩
  refine ⟨hwf.init, fun h0 => absurd ((hwf.empty h0).2.1 ▸ hg) List.not_mem_nil, hlU.areaAligned,
    hlU.areaRegion, hwf.areasNodup, hlU.issued, hlU.metasNodup, hwf.availCount, hwf.availMeta,
    fun x hx => ?_, hwf.boundsMap _ (fun x => (hΦ x).word),
    hwf.reuseMap _ (fun x hx safe => by
      rcases hcase x hx with ⟨rfl, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
      · exact Meta.ReuseSafe.of_fits capacity
      · exact safe), fun x hx => groupOk_upd hΦ hwf hx, fun s hs => ?_, hwf.slotKeys,
    ringClass_upd hΦ hwf, fun sc i hi => ?_, hwf.freeLinked, hwf.ringsNodup,
    fun sc a ha x hx hxa => ?_, ringPartial_upd hΦ hwf, fun x hx hxr => ?_, hwf.reserve, hwf.reserveAligned, hwf.brkOk,
    hlU.regionsDisjoint, hlU.regionsLow, hlU.regionsForeign, hwf.regionsCode, hlU.regionsCtx, fun al hal f hf => ?_,
    hwf.allocsGroup, hlU.groupZone, fun x hx f hf => ?_, hlU.staticApart, hwf.regionsPos, hwf.regionsAboveZero, hwf.regionsBelowTaskSize⟩
  · -- metaOk
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    rcases hcase x0 hx0 with ⟨rfl, he⟩ | ⟨-, he⟩ <;> rw [he]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.metaOk x0 hx0
      exact ⟨h1, h2, h3, MasksOk.orSelf h4 hidx h1 hav, h5⟩
    · exact hwf.metaOk x0 hx0
  · -- slotOk
    obtain ⟨x0, hx0, hxa, hgeo⟩ := hwf.slotOk s hs
    refine ⟨Mallocng.orMeta g idx x0, List.mem_map_of_mem hx0, by rw [(hΦ x0).addr]; exact hxa, ?_⟩
    rcases hcase x0 hx0 with ⟨rfl, he⟩ | ⟨-, he⟩ <;> rw [he]
    · refine SlotGeom.congr (x := x0) (y := { x0 with freed := x0.freed ||| selfMask idx })
        ⟨rfl, rfl, rfl, rfl⟩ hgeo.availClear ?_ hgeo
      show (x0.freed ||| selfMask idx).getLsbD s.idx = false
      rw [BitVec.getLsbD_or, hgeo.freedClear, Ntf.selfMask_bit hidx32]
      simp only [Bool.false_or, decide_eq_false_iff_not]
      exact htr s hs hxa.symm
    · exact hgeo
  · -- ringLinked
    obtain ⟨x0, hx0, hxa, hxp, hxn⟩ := hwf.ringLinked sc i hi
    refine ⟨Mallocng.orMeta g idx x0, List.mem_map_of_mem hx0, by rw [(hΦ x0).addr]; exact hxa, ?_, ?_⟩ <;>
      rcases hcase x0 hx0 with ⟨rfl, he⟩ | ⟨-, he⟩ <;> rw [he] <;> assumption
  · -- ringTail
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    have hxa' : x0.addr = a := by rw [← (hΦ x0).addr]; exact hxa
    obtain ⟨t1, t2⟩ := hwf.ringTail sc a ha x0 hx0 hxa'
    rcases hcase x0 hx0 with ⟨rfl, he⟩ | ⟨-, he⟩ <;> rw [he]
    · refine ⟨t1, fun hz => ?_⟩
      have h1 : (x0.freed ||| selfMask idx).getLsbD idx = true := by
        rw [BitVec.getLsbD_or, Ntf.selfMask_bit hidx32]; simp
      have hz' : (x0.freed ||| selfMask idx) = 0 := hz
      rw [hz'] at h1; simp at h1
    · exact ⟨t1, t2⟩
  · -- offRing
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    rcases hcase x0 hx0 with ⟨rfl, he⟩ | ⟨-, he⟩
    · exact absurd hon (by rw [← (hΦ x0).addr]; exact hxr)
    · rw [he] at hxr ⊢; exact hwf.offRing x0 hx0 hxr
  · -- allocsApart
    have hfree : ∀ x ∈ H.frees, x.addr ∉ [g.addr] := fun x hx hm => by
      rw [List.mem_singleton] at hm
      exact (List.nodup_append.1 hl.metasNodup).2.2 _ (List.mem_map_of_mem hg) _
        (List.mem_map_of_mem hx) hm.symm
    have hid : ∀ x, x.addr ∉ [g.addr] → Mallocng.orMeta g idx x = x := fun x hx => by
      unfold Mallocng.orMeta; rw [ite_eq_right (by simpa using hx)]
    rcases HeapState.mem_fields_updMetas hΦ hid hfree hf with h | h | ⟨x, hx, -, hfx⟩
    · exact hwf.allocsApart al hal f (HeapState.fieldsWithout_sub h)
    · exact hwf.allocsApart al hal f (HeapState.ctx_mem_fields h)
    · have hr : f.range ∈ (HeapState.metaFieldsOf x).map Field.range := by
        rw [← metaFieldsOf_ranges (hΦ x).addr]; exact List.mem_map_of_mem hfx
      obtain ⟨f0, hf0, hr0⟩ := List.mem_map.1 hr
      rw [← hr0]; exact hwf.allocsApart al hal f0 (HeapState.mem_fields_meta hx hf0)
  · -- headerExcl
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    have hs := hΦ x0
    rw [hs.group, hs.addr]
    have hfree : ∀ x ∈ H.frees, x.addr ∉ [g.addr] := fun x hx hm => by
      rw [List.mem_singleton] at hm
      exact (List.nodup_append.1 hl.metasNodup).2.2 _ (List.mem_map_of_mem hg) _
        (List.mem_map_of_mem hx) hm.symm
    have hid : ∀ x, x.addr ∉ [g.addr] → Mallocng.orMeta g idx x = x := fun x hx => by
      unfold Mallocng.orMeta; rw [ite_eq_right (by simpa using hx)]
    rcases HeapState.mem_fields_updMetas hΦ hid hfree hf with h | h | ⟨x, hx, -, hfx⟩
    · exact hwf.headerExcl x0 hx0 f (HeapState.fieldsWithout_sub h)
    · exact hwf.headerExcl x0 hx0 f (HeapState.ctx_mem_fields h)
    · right
      have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
      obtain ⟨r, hr, hk, hw, -⟩ := hl.struct_within hxa
      obtain ⟨rg, hrg, ⟨o, hko⟩, hwg, -⟩ := Ntf.group_region hl hx0
      have hne : r ≠ rg := by intro he; rw [he] at hk; rw [hk] at hko; cases hko
      have hfw : Within f.range (x.addr, metaBytes) := by
        rw [← (hΦ x).addr]; exact metaField_within (by rw [(hΦ x).addr]; exact hl.struct_low hxa) hfx
      exact NumDisjoint.within (Within.trans hfw hw) hwg (hl.regions_disjoint hr hrg hne)

theorem ringed_append_nodup {R : Nat → List (BitVec 64)} {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (hnd : ((List.range 48).flatMap R).Nodup) (ha : a ∉ (List.range 48).flatMap R) :
    ((List.range 48).flatMap (fun i => if i = sc then R sc ++ [a] else R i)).Nodup := by
  have hsplit : List.range 48 = List.range' 0 sc ++ sc :: List.range' (sc + 1) (47 - sc) := by
    rw [List.range_eq_range', show 48 = sc + (48 - sc) by omega, ← List.range'_append,
      show 48 - sc = (47 - sc) + 1 by omega, List.range'_succ]
    simp
  have hA : (List.range' 0 sc).flatMap (fun i => if i = sc then R sc ++ [a] else R i) =
      (List.range' 0 sc).flatMap R :=
    flatMap_congr' fun i hi => by rw [List.mem_range'_1] at hi; rw [if_neg (by omega)]
  have hB : (List.range' (sc + 1) (47 - sc)).flatMap (fun i => if i = sc then R sc ++ [a] else R i) =
      (List.range' (sc + 1) (47 - sc)).flatMap R :=
    flatMap_congr' fun i hi => by rw [List.mem_range'_1] at hi; rw [if_neg (by omega)]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, if_pos rfl, hA, hB]
  rw [hsplit, List.flatMap_append, List.flatMap_cons] at hnd ha
  have hp : ((List.range' 0 sc).flatMap R ++ ((R sc ++ [a]) ++ (List.range' (sc + 1) (47 - sc)).flatMap R)).Perm
      (((List.range' 0 sc).flatMap R ++ (R sc ++ (List.range' (sc + 1) (47 - sc)).flatMap R)) ++ [a]) := by
    rw [List.append_assoc, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact List.perm_append_comm
  rw [hp.nodup_iff]
  exact List.nodup_append.2 ⟨hnd, by simp, fun x hx y hy hxy => by
    rw [List.mem_singleton.1 hy] at hxy; exact ha (hxy ▸ hx)⟩

/-! ## The re-queue at the active ring's tail -/

/-- The metas after `queue` and `a_or`. -/
abbrev reqMeta (H : HeapState) (g : Meta) (idx : Nat) (x : Meta) : Meta :=
  Mallocng.orMeta g idx (queueMeta g ((H.rings g.sc).headD g.addr) ((H.rings g.sc).getLastD g.addr) x)

theorem req_metas (H : HeapState) (g : Meta) (idx : Nat) :
    ((queueState H g).updMetas (Mallocng.orMeta g idx)).metas = H.metas.map (reqMeta H g idx) := by
  unfold queueState HeapState.updMetas HeapState.setRing; simp only [List.map_map]; rfl

theorem req_rings (H : HeapState) (g : Meta) (idx : Nat) (sc : Nat) :
    ((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc =
      if sc = g.sc then H.rings g.sc ++ [g.addr] else H.rings sc := by
  unfold queueState HeapState.updMetas HeapState.setRing; rfl

theorem req_links (H : HeapState) (g : Meta) (idx : Nat) (x : Meta) : (reqMeta H g idx x).prev =
      (queueMeta g ((H.rings g.sc).headD g.addr) ((H.rings g.sc).getLastD g.addr) x).prev ∧
    (reqMeta H g idx x).next =
      (queueMeta g ((H.rings g.sc).headD g.addr) ((H.rings g.sc).getLastD g.addr) x).next := by
  unfold reqMeta Mallocng.orMeta; split <;> exact ⟨rfl, rfl⟩

theorem req_shape (H : HeapState) (g : Meta) (idx : Nat) (x : Meta) : SameShape x (reqMeta H g idx x) :=
  (queueMeta_shape _ _ _ x).trans (orMeta_shape g idx _)

theorem queueMeta_member_links (g : Meta) (hd tl : BitVec 64) {x : Meta} (hng : x.addr ≠ g.addr) :
    (queueMeta g hd tl x).prev = (if x.addr = hd then g.addr else x.prev) ∧
      (queueMeta g hd tl x).next = (if x.addr = tl then g.addr else x.next) := by
  unfold queueMeta; dsimp only
  rw [if_neg hng]
  by_cases h1 : x.addr = hd <;> by_cases h2 : x.addr = tl
  · simp only [eq_true h1, eq_true h2, ↓reduceIte]; exact ⟨trivial, trivial⟩
  · simp only [eq_true h1, eq_false h2, ↓reduceIte]; exact ⟨trivial, trivial⟩
  · simp only [eq_false h1, eq_true h2, ↓reduceIte]; exact ⟨trivial, trivial⟩
  · simp only [eq_false h1, eq_false h2, ↓reduceIte]; exact ⟨trivial, trivial⟩

theorem queueMeta_g_links (g : Meta) {hd tl : BitVec 64} (hgh : g.addr ≠ hd) (hgt : g.addr ≠ tl) :
    (queueMeta g hd tl g).prev = tl ∧ (queueMeta g hd tl g).next = hd := by
  unfold queueMeta; simp [hgh, hgt]

section Requeue

variable (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (hoff : g.addr ∉ H.ringed) (idx : Nat)
include hwf hg hoff

/-- A member of another ring than `g`'s keeps its links. -/
theorem req_other_links {sc : Nat} (hsc : sc ≠ g.sc) {x0 : Meta} (hx0 : x0 ∈ H.metas)
    (hin : x0.addr ∈ H.rings sc) : (reqMeta H g idx x0).prev = x0.prev ∧ (reqMeta H g idx x0).next = x0.next := by
  have hsc48 : sc < 48 := (hwf.ringClass sc x0.addr hin).1
  have hng : x0.addr ≠ g.addr := fun he => hoff (he ▸ mem_ringed hsc48 hin)
  have hht : x0.addr ≠ (H.rings g.sc).headD g.addr ∧ x0.addr ≠ (H.rings g.sc).getLastD g.addr := by
    cases hL : H.rings g.sc with
    | nil => simp only [List.headD_nil, List.getLastD_nil]; exact ⟨hng, hng⟩
    | cons a t =>
      have ha : (a :: t).headD g.addr ∈ H.rings g.sc := by rw [hL]; exact List.mem_cons_self
      have hl : (a :: t).getLastD g.addr ∈ H.rings g.sc := by
        rw [hL, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
        exact List.getLast_mem _
      exact ⟨fun he => hsc (hwf.ring_unique hin (he ▸ ha)), fun he => hsc (hwf.ring_unique hin (he ▸ hl))⟩
  rw [(req_links H g idx x0).1, (req_links H g idx x0).2,
    queueMeta_other g hng hht.1 hht.2]
  exact ⟨rfl, rfl⟩

/-- **The active rings after the re-queue are linked.** -/
theorem req_ringLinked (hsc : g.sc < 48) (sc : Nat) (i : Nat)
    (hi : i < (((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc).length) :
    ∃ x ∈ ((queueState H g).updMetas (Mallocng.orMeta g idx)).metas,
      x.addr = (((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc)[i] ∧
      x.prev = (((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc).getD
        ((i + (((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc).length - 1) %
          (((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc).length) 0 ∧
      x.next = (((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc).getD
        ((i + 1) % (((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc).length) 0 := by
  rw [req_metas]
  generalize hR : ((queueState H g).updMetas (Mallocng.orMeta g idx)).rings sc = R at hi ⊢
  rw [req_rings] at hR
  by_cases hs : sc = g.sc
  · rw [if_pos hs] at hR; subst hR; subst hs
    have hgL : g.addr ∉ H.rings g.sc := fun h => hoff (mem_ringed hsc h)
    have hnd := hwf.rings_nodup hsc
    by_cases hL0 : H.rings g.sc = []
    · simp only [hL0, List.nil_append, List.length_singleton] at hi ⊢
      have : i = 0 := by omega
      subst this
      refine ⟨reqMeta H g idx g, List.mem_map_of_mem hg, by rw [(req_shape H g idx g).addr]; rfl, ?_⟩
      rw [(req_links H g idx g).1, (req_links H g idx g).2, hL0]
      simp only [List.headD_nil, List.getLastD_nil, queueMeta_self]
      exact ⟨rfl, rfl⟩
    · obtain ⟨a, t, hL⟩ := List.exists_cons_of_ne_nil hL0
      have hn : (H.rings g.sc).length = t.length + 1 := by rw [hL]; rfl
      have hhd : (H.rings g.sc).headD g.addr = (H.rings g.sc).getD 0 0 := by rw [hL]; rfl
      have htl : (H.rings g.sc).getLastD g.addr = (H.rings g.sc).getD t.length 0 := by
        rw [hL, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp), Option.getD_some,
          List.getLast_eq_getElem, getD_of_lt (by simp)]; simp
      simp only [List.length_append, List.length_singleton] at hi ⊢
      rw [hn] at hi ⊢
      by_cases hin : i < (H.rings g.sc).length
      · obtain ⟨x0, hx0, hxa, hxp, hxn⟩ := hwf.ringLinked g.sc i hin
        rw [hn] at hxp hxn
        have hng : x0.addr ≠ g.addr := fun he => hgL (he ▸ hxa ▸ List.getElem_mem _)
        refine ⟨reqMeta H g idx x0, List.mem_map_of_mem hx0, ?_, ?_⟩
        · rw [(req_shape H g idx x0).addr, List.getElem_append_left hin]; exact hxa
        obtain ⟨lp, ln⟩ := queueMeta_member_links g ((H.rings g.sc).headD g.addr)
          ((H.rings g.sc).getLastD g.addr) hng
        rw [(req_links H g idx x0).1, (req_links H g idx x0).2, lp, ln]
        have isHd : x0.addr = (H.rings g.sc).headD g.addr ↔ i = 0 := by
          rw [hhd, getD_of_lt (by omega), hxa]
          exact ⟨fun he => nodup_getElem_inj hnd hin (by omega) he, fun he => by subst he; rfl⟩
        have isTl : x0.addr = (H.rings g.sc).getLastD g.addr ↔ i = t.length := by
          rw [htl, getD_of_lt (by omega), hxa]
          exact ⟨fun he => nodup_getElem_inj hnd hin (by omega) he, fun he => by subst he; rfl⟩
        constructor
        · by_cases h0 : i = 0
          · rw [if_pos (isHd.2 h0), h0, show 0 + (t.length + 1 + 1) - 1 = (H.rings g.sc).length by
              omega, Nat.mod_eq_of_lt (by omega), getD_snoc_eq]
          · rw [if_neg (fun he => h0 (isHd.1 he)), hxp, (mod_pred_succ (by omega) (by omega)).1,
              (mod_pred_succ (by omega) (by omega)).2, getD_snoc_lt _ _ (by omega)]
        · by_cases hT : i = t.length
          · rw [if_pos (isTl.2 hT), hT, Nat.mod_eq_of_lt (by omega),
              show t.length + 1 = (H.rings g.sc).length by omega, getD_snoc_eq]
          · rw [if_neg (fun he => hT (isTl.1 he)), hxn, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), getD_snoc_lt _ _ (by omega)]
      · have hi' : i = (H.rings g.sc).length := by omega
        subst hi'
        have hgh : g.addr ≠ (H.rings g.sc).headD g.addr := fun he => hgL (by
          rw [he, hhd, getD_of_lt (by omega)]; exact List.getElem_mem _)
        have hgt : g.addr ≠ (H.rings g.sc).getLastD g.addr := fun he => hgL (by
          rw [he, htl, getD_of_lt (by omega)]; exact List.getElem_mem _)
        obtain ⟨lp, ln⟩ := queueMeta_g_links g hgh hgt
        refine ⟨reqMeta H g idx g, List.mem_map_of_mem hg, ?_, ?_⟩
        · rw [(req_shape H g idx g).addr]; simp
        rw [(req_links H g idx g).1, (req_links H g idx g).2, lp, ln]
        constructor
        · rw [htl, show (H.rings g.sc).length + (t.length + 1 + 1) - 1 = t.length + (t.length + 1 + 1)
            by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), getD_snoc_lt _ _ (by omega)]
        · rw [hhd, hn, Nat.mod_self, getD_snoc_lt _ _ (by omega)]
  · rw [if_neg hs] at hR; subst hR
    obtain ⟨x0, hx0, hxa, hxp, hxn⟩ := hwf.ringLinked sc i hi
    obtain ⟨lp, ln⟩ := req_other_links hwf hg hoff idx hs hx0 (hxa ▸ List.getElem_mem _)
    exact ⟨reqMeta H g idx x0, List.mem_map_of_mem hx0, by rw [(req_shape H g idx x0).addr]; exact hxa,
      by rw [lp]; exact hxp, by rw [ln]; exact hxn⟩

end Requeue

theorem queueMeta_masks (g : Meta) (hd tl : BitVec 64) (x : Meta) :
    (queueMeta g hd tl x).avail = x.avail ∧ (queueMeta g hd tl x).freed = x.freed := by
  unfold queueMeta; dsimp only; split <;> split <;> split <;> exact ⟨rfl, rfl⟩

theorem req_masks (H : HeapState) (g : Meta) (idx : Nat) (x : Meta) :
    (reqMeta H g idx x).avail = x.avail ∧
      (reqMeta H g idx x).freed = if x.addr = g.addr then x.freed ||| selfMask idx else x.freed := by
  have hq := queueMeta_masks g ((H.rings g.sc).headD g.addr) ((H.rings g.sc).getLastD g.addr) x
  have ha := (queueMeta_shape g ((H.rings g.sc).headD g.addr) ((H.rings g.sc).getLastD g.addr) x).addr
  unfold reqMeta Mallocng.orMeta
  rw [ha]
  split
  · exact ⟨hq.1, by rw [hq.2]⟩
  · exact hq

/-- **The re-queue at the active ring's tail, then `a_or`, keeps `HeapWF`** (`g` full and off
every ring, slot `idx` in transit). -/
theorem HeapWF.requeue (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) {idx : Nat}
    (hidx : idx ≤ g.lastIdx) (hav : g.avail.getLsbD idx = false)
    (htr : ∀ s ∈ H.slots, s.owner = g.addr → s.idx ≠ idx) (hz : g.freed ||| g.avail = 0)
    (hact : H.active g.sc ≠ g.addr) (hsc : g.sc < 48) (capacity : 16 * sizeClass g.sc ≤ g.stride) :
    HeapWF E ((queueState H g).updMetas (Mallocng.orMeta g idx)) := by
  have hl := hwf.layout
  have hoff := Ntf.off_ring hwf hg hz hact
  obtain ⟨ga0, gf0, -, -⟩ := hwf.offRing g hg hoff
  have hgL : g.addr ∉ H.rings g.sc := fun h => hoff (mem_ringed hsc h)
  have hlast : g.lastIdx < 32 := (hwf.metaOk g hg).1
  have hidx32 : idx < 32 := by omega
  have hlQ : HeapLayout E ((queueState H g).updMetas (Mallocng.orMeta g idx)) :=
    ((hl.setRing g.sc _).updMetas (queueMeta_shape g _ _)).updMetas (orMeta_shape g idx)
  have hM := req_metas H g idx
  have hR := req_rings H g idx
  have hS := req_shape H g idx
  -- `g` is the only meta at its address
  have huniq : ∀ x0 ∈ H.metas, x0.addr = g.addr → x0 = g := fun x0 hx0 h => hl.meta_unique hg hx0 h
  -- `g` is full, hence not partially activated
  have hnp : ¬ g.activeIdx < g.lastIdx := fun h => by
    have := (hwf.metaOk g hg).2.2.2.1.inactiveFreed g.lastIdx h (Nat.le_refl _)
    rw [gf0] at this; simp at this
  refine ⟨hwf.init, fun h0 => absurd ((hwf.empty h0).2.1 ▸ hg) List.not_mem_nil, hlQ.areaAligned,
    hlQ.areaRegion, hwf.areasNodup, hlQ.issued, hlQ.metasNodup, hwf.availCount, hwf.availMeta,
    fun x hx => ?_, by rw [hM]; exact hwf.boundsMap _ (fun x => (hS x).word),
    (by
      rw [hM]
      apply hwf.reuseMap
      intro x hx safe
      have shape := hS x
      obtain ⟨a, f⟩ := req_masks H g idx x
      by_cases hit : x.addr = g.addr
      · obtain rfl := huniq x hx hit
        exact Meta.ReuseSafe.of_fits (by rw [shape.sc, shape.stride]; exact capacity)
      · exact safe.of_masks shape a (by simpa only [ite_eq_right hit] using f)),
    fun x hx => ?_, fun s hs => ?_, hwf.slotKeys, fun sc a ha => ?_,
    req_ringLinked hwf hg hoff idx hsc, hwf.freeLinked, ?_, fun sc a ha x hx hxa => ?_,
    fun sc => ?_, fun x hx hxr => ?_, hwf.reserve, hwf.reserveAligned, hwf.brkOk, hlQ.regionsDisjoint, hlQ.regionsLow,
    hlQ.regionsForeign, hwf.regionsCode, hlQ.regionsCtx, fun al hal f hf => ?_, hwf.allocsGroup, hlQ.groupZone, fun x hx f hf => ?_,
    hlQ.staticApart, hwf.regionsPos, hwf.regionsAboveZero, hwf.regionsBelowTaskSize⟩
  · -- metaOk
    rw [hM] at hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.metaOk x0 hx0
    have hs := hS x0
    obtain ⟨ma, mf⟩ := req_masks H g idx x0
    refine ⟨by rw [hs.lastIdx]; exact h1, by rw [hs.sc]; exact h2, by rw [hs.freeable]; exact h3, ?_,
      by rw [hs.sc, hs.lastIdx, hs.maplen]; exact h5⟩
    by_cases hxg : x0.addr = g.addr
    · rw [if_pos hxg] at mf
      have hor := MasksOk.orSelf h4 (idx := idx) (by rw [huniq x0 hx0 hxg]; exact hidx) h1
        (by rw [huniq x0 hx0 hxg]; exact hav)
      exact MasksOk.congr (x := { x0 with freed := x0.freed ||| selfMask idx })
        ⟨hs.addr, hs.group, hs.word, hs.activeByte⟩ ma mf hor
    · rw [if_neg hxg] at mf
      exact MasksOk.congr hs ma mf h4
  · -- groupOk
    rw [hM] at hx ⊢
    exact groupOk_upd hS hwf hx
  · -- slotOk
    obtain ⟨x0, hx0, hxa, hgeo⟩ := hwf.slotOk s hs
    refine ⟨reqMeta H g idx x0, by rw [hM]; exact List.mem_map_of_mem hx0,
      by rw [(hS x0).addr]; exact hxa, ?_⟩
    obtain ⟨ma, mf⟩ := req_masks H g idx x0
    refine SlotGeom.congr (hS x0) (by rw [ma]; exact hgeo.availClear) ?_ hgeo
    rw [mf]; split
    · next hxg =>
      rw [BitVec.getLsbD_or, hgeo.freedClear, Ntf.selfMask_bit hidx32]
      simp only [Bool.false_or, decide_eq_false_iff_not]
      exact htr s hs (hxa.symm.trans hxg)
    · exact hgeo.freedClear
  · -- ringClass
    rw [hR] at ha
    split at ha
    · next hs' =>
      subst hs'
      rcases List.mem_append.1 ha with h | h
      · obtain ⟨h1, x0, hx0, hxa, hxs⟩ := hwf.ringClass g.sc a h
        exact ⟨h1, reqMeta H g idx x0, by rw [hM]; exact List.mem_map_of_mem hx0,
          by rw [(hS x0).addr]; exact hxa, by rw [(hS x0).sc]; exact hxs⟩
      · rw [List.mem_singleton.1 h]
        exact ⟨hsc, reqMeta H g idx g, by rw [hM]; exact List.mem_map_of_mem hg, (hS g).addr,
          (hS g).sc⟩
    · obtain ⟨h1, x0, hx0, hxa, hxs⟩ := hwf.ringClass sc a ha
      exact ⟨h1, reqMeta H g idx x0, by rw [hM]; exact List.mem_map_of_mem hx0,
        by rw [(hS x0).addr]; exact hxa, by rw [(hS x0).sc]; exact hxs⟩
  · -- ringsNodup
    show ((List.range 48).flatMap _).Nodup
    have e : ((queueState H g).updMetas (Mallocng.orMeta g idx)).rings =
        (fun i => if i = g.sc then H.rings g.sc ++ [g.addr] else H.rings i) := funext hR
    rw [e]
    exact ringed_append_nodup hsc hwf.ringsNodup hoff
  · -- ringTail
    rw [hR] at ha; rw [hM] at hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    have hxa0 : x0.addr = a := by rw [← (hS x0).addr]; exact hxa
    obtain ⟨ma, mf⟩ := req_masks H g idx x0
    split at ha
    · next hs' =>
      subst hs'
      by_cases hL0 : H.rings g.sc = []
      · rw [hL0] at ha; simp at ha
      · rw [List.tail_append_of_ne_nil hL0] at ha
        rcases List.mem_append.1 ha with h | h
        · have hne : x0.addr ≠ g.addr := fun he => hgL (he ▸ hxa0 ▸ List.mem_of_mem_tail h)
          rw [ma, mf, if_neg hne]
          exact hwf.ringTail g.sc a h x0 hx0 hxa0
        · have hxg : x0.addr = g.addr := hxa0.trans (List.mem_singleton.1 h)
          rw [ma, mf, if_pos hxg, huniq x0 hx0 hxg, ga0, gf0]
          refine ⟨rfl, fun hz' => ?_⟩
          have h1 : ((0 : BitVec 32) ||| selfMask idx).getLsbD idx = true := by
            rw [BitVec.getLsbD_or, Ntf.selfMask_bit hidx32]; simp
          rw [hz'] at h1; simp at h1
    · next hs' =>
      have hin : x0.addr ∈ H.rings sc := hxa0 ▸ List.mem_of_mem_tail ha
      have hne : x0.addr ≠ g.addr := fun he =>
        hoff (he ▸ mem_ringed (hwf.ringClass sc x0.addr hin).1 hin)
      rw [ma, mf, if_neg hne]
      exact hwf.ringTail sc a ha x0 hx0 hxa0
  · -- ringPartial
    have e1 : ∀ a, (((queueState H g).updMetas (Mallocng.orMeta g idx)).metas.any fun x =>
        x.addr == a && decide (x.activeIdx < x.lastIdx)) =
        (H.metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx)) := by
      intro a; rw [hM, List.any_map]; congr 1; funext x
      simp only [Function.comp, (hS x).addr, (hS x).activeIdx, (hS x).lastIdx]
    simp only [e1]
    rw [hR]
    split
    · next hs' =>
      subst hs'
      have hgp : (H.metas.any fun x => x.addr == g.addr && decide (x.activeIdx < x.lastIdx)) = false := by
        rw [List.any_eq_false]; intro x hx hxp
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxp
        rw [huniq x hx hxp.1] at hxp; exact hnp hxp.2
      rw [List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil, hgp, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, Nat.add_zero]
      exact hwf.ringPartial g.sc
    · exact hwf.ringPartial sc
  · -- offRing
    rw [hM] at hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    rw [(hS x0).addr] at hxr
    have hgQ : g.addr ∈ ((queueState H g).updMetas (Mallocng.orMeta g idx)).ringed :=
      List.mem_flatMap.2 ⟨g.sc, List.mem_range.2 hsc, by rw [hR, if_pos rfl]; simp⟩
    have hne : x0.addr ≠ g.addr := fun he => hxr (he ▸ hgQ)
    have hoff0 : x0.addr ∉ H.ringed := fun hr => hxr (by
      obtain ⟨sc', hsc', hin⟩ := List.mem_flatMap.1 hr
      refine List.mem_flatMap.2 ⟨sc', hsc', ?_⟩
      rw [hR]; split
      · next h => subst h; exact List.mem_append_left _ hin
      · exact hin)
    obtain ⟨o1, o2, o3, o4⟩ := hwf.offRing x0 hx0 hoff0
    obtain ⟨ma, mf⟩ := req_masks H g idx x0
    have hht : x0.addr ≠ (H.rings g.sc).headD g.addr ∧ x0.addr ≠ (H.rings g.sc).getLastD g.addr := by
      by_cases hL0 : H.rings g.sc = []
      · rw [hL0]; exact ⟨hne, hne⟩
      · have hh : (H.rings g.sc).headD g.addr ∈ H.rings g.sc := by
          obtain ⟨a, t, hL⟩ := List.exists_cons_of_ne_nil hL0
          rw [hL]; exact List.mem_cons_self
        have ht : (H.rings g.sc).getLastD g.addr ∈ H.rings g.sc := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hL0]
          exact List.getLast_mem _
        exact ⟨fun he => hoff0 (he ▸ mem_ringed hsc hh), fun he => hoff0 (he ▸ mem_ringed hsc ht)⟩
    obtain ⟨lp, ln⟩ := req_links H g idx x0
    rw [queueMeta_other g hne hht.1 hht.2] at lp ln
    rw [ma, mf, if_neg hne, lp, ln]
    exact ⟨o1, o2, o3, o4⟩
  all_goals
    -- the fields after the re-queue: untouched, the context's, or the updated metas' own
    have hQ : (queueState H g).updMetas (Mallocng.orMeta g idx) =
        (H.setRing g.sc (H.rings g.sc ++ [g.addr])).updMetas
          (Mallocng.orMeta g idx ∘ queueMeta g ((H.rings g.sc).headD g.addr) ((H.rings g.sc).getLastD g.addr)) := by
      unfold queueState; rw [updMetas_updMetas]
    have hΦ : ∀ x, SameShape x ((Mallocng.orMeta g idx ∘ queueMeta g ((H.rings g.sc).headD g.addr)
        ((H.rings g.sc).getLastD g.addr)) x) := fun x =>
      (queueMeta_shape g _ _ x).trans (orMeta_shape g idx _)
    have hmetaA : ∀ b, (b = (H.rings g.sc).headD g.addr ∨ b = (H.rings g.sc).getLastD g.addr) →
        b ∈ H.metaAddrs := by
      intro b hb
      by_cases hL0 : H.rings g.sc = []
      · rw [hL0] at hb; simp only [List.headD_nil, List.getLastD_nil, or_self] at hb
        rw [hb]; exact List.mem_map_of_mem hg
      · have hin : b ∈ H.rings g.sc := by
          rcases hb with rfl | rfl
          · obtain ⟨a, t, hL⟩ := List.exists_cons_of_ne_nil hL0; rw [hL]; exact List.mem_cons_self
          · rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hL0]; exact List.getLast_mem _
        obtain ⟨-, x, hx, hxa, -⟩ := hwf.ringClass g.sc b hin
        rw [← hxa]; exact List.mem_map_of_mem hx
    have hfree : ∀ x ∈ (H.setRing g.sc (H.rings g.sc ++ [g.addr])).frees,
        x.addr ∉ [g.addr, (H.rings g.sc).headD g.addr, (H.rings g.sc).getLastD g.addr] := by
      intro x hx hm
      have hxF : x.addr ∈ H.freeAddrs := List.mem_map_of_mem hx
      have hb : x.addr ∈ H.metaAddrs := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h
        · rw [h]; exact List.mem_map_of_mem hg
        · exact hmetaA _ (Or.inl h)
        · exact hmetaA _ (Or.inr h)
      exact (List.nodup_append.1 hl.metasNodup).2.2 _ hb _ hxF rfl
    have hid : ∀ x, x.addr ∉ [g.addr, (H.rings g.sc).headD g.addr, (H.rings g.sc).getLastD g.addr] →
        (Mallocng.orMeta g idx ∘ queueMeta g ((H.rings g.sc).headD g.addr)
          ((H.rings g.sc).getLastD g.addr)) x = x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [Function.comp]
      rw [queueMeta_other g hx.1 hx.2.1 hx.2.2]
      unfold Mallocng.orMeta; rw [if_neg hx.1]
  · -- allocsApart
    rw [hQ] at hf
    rcases HeapState.mem_fields_updMetas hΦ hid hfree hf with h | h | ⟨x, hx, -, hfx⟩
    · exact hwf.allocsApart al hal f (HeapState.fieldsWithout_sub (H := H) h)
    · have hr : f.range ∈ H.ctxFields.map Field.range := by
        rw [← HeapState.ctxFields_ranges (H.setRing g.sc (H.rings g.sc ++ [g.addr])) H]
        exact List.mem_map_of_mem h
      obtain ⟨f0, hf0, hr0⟩ := List.mem_map.1 hr
      rw [← hr0]; exact hwf.allocsApart al hal f0 (HeapState.ctx_mem_fields hf0)
    · have hr : f.range ∈ (HeapState.metaFieldsOf x).map Field.range := by
        rw [← metaFieldsOf_ranges (hΦ x).addr]; exact List.mem_map_of_mem hfx
      obtain ⟨f0, hf0, hr0⟩ := List.mem_map.1 hr
      rw [← hr0]; exact hwf.allocsApart al hal f0 (HeapState.mem_fields_meta hx hf0)
  · -- headerExcl
    rw [hM] at hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    rw [(hS x0).group, (hS x0).addr]
    rw [hQ] at hf
    rcases HeapState.mem_fields_updMetas hΦ hid hfree hf with h | h | ⟨x, hx, -, hfx⟩
    · exact hwf.headerExcl x0 hx0 f (HeapState.fieldsWithout_sub (H := H) h)
    · right
      obtain ⟨rg, hrg, -, hwg, -⟩ := Ntf.group_region hl hx0
      exact NumDisjoint.within (ctxField_within h) hwg (hl.regionsCtx rg hrg).symm
    · right
      have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
      obtain ⟨r, hr, hk, hw, -⟩ := hl.struct_within hxa
      obtain ⟨rg, hrg, ⟨o, hko⟩, hwg, -⟩ := Ntf.group_region hl hx0
      have hne : r ≠ rg := by intro he; rw [he] at hk; rw [hk] at hko; cases hko
      have hfw : Within f.range (x.addr, metaBytes) := by
        rw [← (hΦ x).addr]; exact metaField_within (by rw [(hΦ x).addr]; exact hl.struct_low hxa) hfx
      exact NumDisjoint.within (Within.trans hfw hw) hwg (hl.regions_disjoint hr hrg hne)

/-! ## Every outcome -/

theorem allocs_sub {H X : HeapState} (hk : NtfKeeps H X) : ∀ al ∈ X.allocs, al ∈ H.allocs := by
  intro al hal
  unfold HeapState.allocs at hal ⊢
  obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.1 hal
  exact List.mem_filterMap.2 ⟨s, hk.slots s hs, hsa⟩

/-- `free_meta(g)` after the release's first stage (and the recursive call): `HeapWF` again. -/
theorem release_wf {H X : HeapState} (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
    (hX : HeapWF E X) (hk : NtfKeeps (dropMeta (unring H g) g) X) :
    HeapWF E (freeQueue X g.addr) := by
  have hl := hwf.layout
  have k1 := (NtfKeeps.unring H g).trans (NtfKeeps.dropMeta (unring H g) g)
  refine hX.freeQueue (issued_keeps (k1.trans hk)
      (hl.issued g.addr (List.mem_append_left _ (List.mem_map_of_mem hg))))
    (fun hm => notin_release hl hg (hk.addrs _ hm)) fun al hal => ?_
  exact allocs_apart_links hwf hg al (allocs_sub (k1.trans hk) al hal)

/-- **Every outcome of `nontrivial_free` is well formed.** -/
theorem NtfRel.wf {H : HeapState} {g : Meta} {idx : Nat} {H' : HeapState}
    {mi : BitVec 64 × BitVec 64} (h : NtfRel H g idx H' mi) :
    HeapWF E H → g ∈ H.metas → idx ≤ g.lastIdx → g.avail.getLsbD idx = false →
      g.freed.getLsbD idx = false → (∀ s ∈ H.slots, s.owner = g.addr → s.idx ≠ idx) →
      HeapWF E H' := by
  induction h with
  | @orOnly H g idx hcase capacity =>
    intro hwf hg hidx hav hfr htr
    have hon : g.addr ∈ H.ringed := by
      rcases hcase with hm | ha
      · exact Classical.byContradiction fun hoff => hm (by
          obtain ⟨h1, h2, -, -⟩ := hwf.offRing g hg hoff; rw [h1, h2]; rfl)
      · have hz : g.addr ≠ 0 :=
          hwf.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hg))
        have hin : g.addr ∈ H.rings g.sc := by
          unfold HeapState.active at ha
          cases hL : H.rings g.sc with
          | nil => rw [hL] at ha; exact absurd ha.symm hz
          | cons a t => rw [hL] at ha; rw [← ha]; exact List.mem_cons_self
        exact mem_ringed (hwf.ringClass g.sc g.addr hin).1 hin
    exact hwf.orMeta hg hidx hav hfr htr hon capacity
  | @requeue H g idx hmask hhead hsc capacity =>
    intro hwf hg hidx hav hfr htr
    exact hwf.requeue hg hidx hav htr hmask hhead hsc capacity
  | @releaseMapped H g idx hg' hall hmap =>
    intro hwf hg hidx hav hfr htr
    have hns := Ntf.noSlots_of_hall hwf hg hidx hav hfr htr hall
    exact release_wf hwf hg (hwf.release hg hns) (NtfKeeps.refl _)
  | @releaseNested H g idx H'' mi hg' hall hmap s hs hocc p hp hpo hrec ih =>
    intro hwf hg hidx hav hfr htr
    have hns := Ntf.noSlots_of_hall hwf hg hidx hav hfr htr hall
    have hX := hwf.release hg hns
    -- the enclosing slot's geometry for `p`
    obtain ⟨p0, hp0, hp0a, hgeo⟩ := hwf.slotOk s hs
    obtain ⟨p1, hr⟩ := rel_of_mem hwf hg hp
    have e : p1 = p0 := hwf.layout.meta_unique hp0 hr.mem (by rw [← hr.shape.addr, hpo, hp0a])
    subst e
    have hga : p.avail.getLsbD s.idx = false ∧ p.freed.getLsbD s.idx = false := by
      rcases hr.masks with ⟨ha, hf⟩ | ⟨-, -, ha, hf⟩
      · rw [ha, hf]; exact ⟨hgeo.availClear, hgeo.freedClear⟩
      · rw [ha, hf, BitVec.getLsbD_and, BitVec.getLsbD_and, hgeo.freedClear]; exact ⟨rfl, rfl⟩
    have hgeoP := SlotGeom.congr hr.shape hga.1 hga.2 hgeo
    have htrX : ∀ s' ∈ (dropMeta (unring H g) g).slots, s'.owner = p.addr → s'.idx ≠ s.idx := by
      intro s' hs' ho hi
      have hs'H : s' ∈ H.slots := slots_release_sub hwf hg hs'
      have hkey : (s'.owner, s'.idx) = (s.owner, s.idx) := by rw [ho, hi, hpo]
      have := inj_of_nodup_map hwf.slotKeys hs'H hs hkey
      subst this
      have := (List.mem_filter.1 hs').2
      simp [hocc] at this
    have hH'' := ih hX hp hgeoP.idxLe hgeoP.availClear hgeoP.freedClear htrX
    exact release_wf hwf hg hH'' hrec.keeps

end ProvableZdr.Mallocng
