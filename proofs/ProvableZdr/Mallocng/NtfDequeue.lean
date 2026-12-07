import ProvableZdr.Mallocng.NtfNested

/-!
# `nontrivial_free`: leaving the ring (`dequeue`, `activate_group`)

Where a released group stands on its class's ring, read off `g->next`: off every ring (0), alone
(itself), or with distinct neighbours. The three `dequeue` paths of the release, each ending at
block 42 with the memory realising `unring H g`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

variable {E : HeapEnv} {H : HeapState}

/-- In a list without duplicates, an entry is its own cyclic successor only in a singleton. -/
theorem nodup_succ_self {L : List (BitVec 64)} (hnd : L.Nodup) {k : Nat} (hk : k < L.length)
    (h : L.getD ((k + 1) % L.length) 0 = L[k]) : L.length = 1 := by
  have hm : (k + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  rw [getD_of_lt hm] at h
  have he := nodup_getElem_inj hnd hm hk h
  rcases Nat.lt_or_ge (k + 1) L.length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at he; omega
  · have e : k + 1 = L.length := by omega
    rw [e, Nat.mod_self] at he; omega

/-- A ring member's address is not 0. -/
theorem ring_ne_zero (hwf : HeapWF E H) {sc : Nat} {a : BitVec 64} (ha : a ∈ H.rings sc) : a ≠ 0 := by
  obtain ⟨-, x, hx, hxa, -⟩ := hwf.ringClass sc a ha
  rw [← hxa]; exact hwf.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hx))

/-- **Off every ring** (`g->next == 0`): releasing leaves the heap as it is. -/
theorem ring_off (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (hn : g.next = 0) :
    g.addr ∉ H.rings g.sc ∧ unring H g = H := by
  have hoff : g.addr ∉ H.rings g.sc := fun hr =>
    ring_ne_zero hwf ((hwf.neighbours hg).1 hr).2 hn
  refine ⟨hoff, ?_⟩
  unfold unring; rw [if_neg hoff]

/-- The index of a ring member and its links. -/
theorem ring_index (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (hr : g.addr ∈ H.rings g.sc) :
    ∃ k, ∃ hk : k < (H.rings g.sc).length, (H.rings g.sc)[k] = g.addr ∧
      g.prev = (H.rings g.sc).getD ((k + (H.rings g.sc).length - 1) % (H.rings g.sc).length) 0 ∧
      g.next = (H.rings g.sc).getD ((k + 1) % (H.rings g.sc).length) 0 := by
  obtain ⟨k, hk, hkg⟩ := List.getElem_of_mem hr
  obtain ⟨x, hx, hxa, hxp, hxn⟩ := hwf.ringLinked g.sc k hk
  have := hwf.layout.meta_unique hg hx (hxa.trans hkg)
  subst this
  exact ⟨k, hk, hkg, hxp, hxn⟩

/-- **Alone on its ring** (`g->next == g`). -/
theorem ring_alone (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (hn : g.next = g.addr) :
    H.rings g.sc = [g.addr] ∧ g.prev = g.addr ∧ H.active g.sc = g.addr ∧ g.sc < 48 := by
  have hz : g.addr ≠ 0 := hwf.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hg))
  have hr : g.addr ∈ H.rings g.sc := Classical.byContradiction fun hr =>
    hz (hn.symm.trans ((hwf.neighbours hg).2 hr).2)
  have hsc : g.sc < 48 := (hwf.ringClass g.sc g.addr hr).1
  obtain ⟨k, hk, hkg, hp, hnx⟩ := ring_index hwf hg hr
  have hnd := hwf.rings_nodup hsc
  have hlen := nodup_succ_self hnd hk (by rw [← hnx, hn, hkg])
  have hL : H.rings g.sc = [g.addr] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
    rw [ha] at hr ⊢; rw [List.mem_singleton.1 hr]
  refine ⟨hL, ?_, ?_, hsc⟩
  · rw [hp]; simp [hL, Nat.mod_one]
  · unfold HeapState.active; rw [hL]; rfl

theorem pred_mod {k n : Nat} (hk : k < n) :
    (k + n - 1) % n = if k = 0 then n - 1 else k - 1 := by
  split
  · next h => subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · next h =>
    rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **With distinct neighbours** (`g->next ∉ {0, g}`): on its ring with at least one other
member; the heads of the ring once `g` is erased. -/
theorem ring_multi (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (hn0 : g.next ≠ 0)
    (hng : g.next ≠ g.addr) :
    g.addr ∈ H.rings g.sc ∧ g.sc < 48 ∧ g.prev ≠ g.addr ∧
      (∃ pm ∈ H.metas, pm.addr = g.prev) ∧ (∃ nm ∈ H.metas, nm.addr = g.next) ∧
      (H.active g.sc = g.addr → ((H.rings g.sc).erase g.addr).headD 0 = g.next ∧
        ∀ x ∈ H.metas, x.addr = g.next → x.avail = 0) ∧
      (H.active g.sc ≠ g.addr → ((H.rings g.sc).erase g.addr).headD 0 = H.active g.sc) := by
  have hr : g.addr ∈ H.rings g.sc := Classical.byContradiction fun hr =>
    hn0 ((hwf.neighbours hg).2 hr).2
  have hsc : g.sc < 48 := (hwf.ringClass g.sc g.addr hr).1
  obtain ⟨k, hk, hkg, hp, hnx⟩ := ring_index hwf hg hr
  have hnd := hwf.rings_nodup hsc
  have hlen : 2 ≤ (H.rings g.sc).length := by
    have : (H.rings g.sc).length ≠ 1 := fun h1 => hng (by
      rw [hnx, h1, Nat.mod_one, getD_of_lt (by omega)]
      have : k = 0 := by omega
      subst this; exact hkg)
    omega
  obtain ⟨hpr, hnr⟩ := (hwf.neighbours hg).1 hr
  obtain ⟨-, pm, hpm, hpma, -⟩ := hwf.ringClass g.sc g.prev hpr
  obtain ⟨-, nm, hnm, hnma, -⟩ := hwf.ringClass g.sc g.next hnr
  have hpg : g.prev ≠ g.addr := by
    intro he
    have hm : (k + (H.rings g.sc).length - 1) % (H.rings g.sc).length < (H.rings g.sc).length :=
      Nat.mod_lt _ (by omega)
    rw [hp, getD_of_lt hm, ← hkg] at he
    have := nodup_getElem_inj hnd hm hk he
    rw [pred_mod hk] at this
    split at this <;> omega
  refine ⟨hr, hsc, hpg, ⟨pm, hpm, hpma⟩, ⟨nm, hnm, hnma⟩, fun hact => ?_, fun hact => ?_⟩
  · -- `g` heads the ring: index 0
    cases hL : H.rings g.sc with
    | nil => rw [hL] at hlen; cases hlen
    | cons a t =>
      have ha : a = g.addr := by
        unfold HeapState.active at hact; rw [hL] at hact; exact hact
      have hk0 : k = 0 := by
        have h0 : (H.rings g.sc)[0]'(by omega) = g.addr := by simp only [hL]; exact ha
        exact nodup_getElem_inj hnd hk (by omega) (hkg.trans h0.symm)
      subst hk0
      have hnext : g.next = t.headD 0 := by
        rw [hnx, hL, Nat.mod_eq_of_lt (by rw [hL] at hlen; simp at hlen ⊢; omega)]
        cases t with
        | nil => rw [hL] at hlen; simp at hlen
        | cons b u => rfl
      refine ⟨?_, fun x hx hxa => ?_⟩
      · rw [ha, List.erase_cons_head]; exact hnext.symm
      · have hmem : g.next ∈ (H.rings g.sc).tail := by
          rw [hL, hnext]; simp only [List.tail_cons]
          cases t with
          | nil => rw [hL] at hlen; simp at hlen
          | cons b u => exact List.mem_cons_self
        exact (hwf.ringTail g.sc g.next hmem x hx hxa).1
  · cases hL : H.rings g.sc with
    | nil => rw [hL] at hlen; cases hlen
    | cons a t =>
      have ha : a ≠ g.addr := by
        intro h; apply hact; unfold HeapState.active; rw [hL]; exact h
      unfold HeapState.active; rw [hL, List.erase_cons_tail (by simpa using ha)]; rfl

theorem dequeueState_active (H : HeapState) (g : Meta) :
    (dequeueState H g).active g.sc = ((H.rings g.sc).erase g.addr).headD 0 := by
  unfold dequeueState HeapState.updMetas HeapState.setRing HeapState.active; simp

theorem unring_alone {g : Meta} (hL : H.rings g.sc = [g.addr]) : unring H g = dequeueState H g := by
  have hin : g.addr ∈ H.rings g.sc := by rw [hL]; exact List.mem_singleton_self _
  have h0 : (dequeueState H g).active g.sc = 0 := by
    rw [dequeueState_active, hL]; simp
  unfold unring; rw [ite_eq_left hin, ite_eq_right (fun h => h.2 h0)]

theorem active_fact {X : HeapState} {m : KernelData} (hmem : HeapMem E m X) {sc : Nat} (hsc : sc < 48) :
    Readable m (activeAddr sc) 8 ∧ memLoad m (activeAddr sc) 64 = X.active sc := by
  have hf : (HeapState.ctxField (0x50 + 8 * sc) 8 (X.active sc)) ∈ X.fields := by
    unfold HeapState.fields HeapState.ctxFields
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr
      ⟨sc, hsc, rfl⟩))))))))
  have := hmem.fields _ hf
  exact ⟨this.1, this.2.trans (BitVec.setWidth_eq _)⟩

theorem group_byte {X : HeapState} {m : KernelData} (hmem : HeapMem E m X) {x : Meta}
    (hx : x ∈ X.metas) : Readable m (x.group + 8) 1 ∧ memLoad m (x.group + 8) 8 = x.activeByte := by
  have := hmem.fields _ (HeapState.mem_fields_group hx
    (f := ⟨x.group + 8, 1, x.activeByte.setWidth 64⟩) (by simp [HeapState.groupFieldsOf]))
  exact ⟨this.1, this.2.trans (setWidth_hdr _)⟩

theorem dequeueMeta_masks (g x : Meta) :
    (dequeueMeta g x).avail = x.avail ∧ (dequeueMeta g x).freed = x.freed := by
  unfold dequeueMeta; dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> split <;> exact ⟨rfl, rfl⟩

theorem HeapLayout.dequeued (hl : HeapLayout E H) (g : Meta) : HeapLayout E (dequeueState H g) :=
  (hl.setRing g.sc _).updMetas (dequeueMeta_shape g)

/-- A sub-range of a meta struct, by offset. -/
theorem struct_sub {a : BitVec 64} (hlow : a.toNat + metaBytes ≤ Memory.userLimit) {o n : Nat}
    (h : o + n ≤ 40) : Within (a + BitVec.ofNat 64 o, n) (a, metaBytes) := by
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    toNat_add_small (by unfold Memory.userLimit metaBytes at *; omega)
  simp only [Within]; rw [e]; unfold metaBytes; omega

namespace Ntf

theorem add_arith3 (a b c d B : Nat) (h : a + b + c ≤ d) : a + (b + (c + B)) ≤ d + B := by omega

theorem arith8 (B : Nat) :
    8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (230 + B)))))))) ≤ 300 + B := by omega

theorem add_arith4 (a b c d e B : Nat) (h : a + b + c + d ≤ e) :
    a + (b + (c + (d + B))) ≤ e + B := by omega

section Mid

variable {c : NtfCtx} (hp : NtfPre c c.call.args c.call.mem) (he : Entry c c.call.args c.call.mem)
include hp he

/-- The memory after the push of RBX, as a `MidMem` of the heap at entry. -/
theorem mid_push : MidMem c c.H (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) := by
  obtain ⟨hmem1, hinj1, hk1, -, hpush, hret, -⟩ := after_push hp he
  exact ⟨he.wf.layout, hmem1, hinj1, hk1, hpush, hret⟩

/-- **Blocks 42, 43**: re-read the class and the count, then the usage update. -/
theorem from42 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h8 : Value.get 64 v[8] = ctxAddr)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (230 + ntfBound (64 - c.g.sc - 1))
      (atBlock 42 Fn.nontrivial_free.b42 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨g', hg', hgs⟩ := g_unring hp he
  have F := MetaFacts.of_fields fun f hf => hm.mem.fields f (HeapState.mem_fields_meta hg' hf)
  have w16 : memLoad mm (c.g.addr + 32) 16 = c.g.word.setWidth 16 := hgs.word ▸ hgs.addr ▸ F.word16
  have w8 : memLoad mm (c.g.addr + 32) 8 = c.g.word.setWidth 8 := hgs.word ▸ hgs.addr ▸ F.word8
  have r8 : Readable mm (c.g.addr + 32) 8 := hgs.addr ▸ F.word.1
  obtain ⟨v1, s42, k42, -, -, f3, f4, -, -, f8, -, -, f23, f0⟩ :=
    b42_step v mm (g := c.g) h3 (r8.sub (Nat.le_refl _) (by omega)) w16
  rw [ite_eq_right (show ¬ 47 < c.g.sc by omega)] at s42
  obtain ⟨v2, s43, k43, g0, g3, g4, -, -, g8, -, g23, g2, g10⟩ :=
    b43_step v1 mm (g := c.g) (by rw [f3]; exact h3) f0 hsc (r8.sub (Nat.le_refl _) (by omega)) w8
  obtain ⟨o, x, hpost⟩ := from44 hp he hall hsc hm ((hk.trans k42).trans k43)
    (by rw [g3, f3]; exact h3) (by rw [g4, f4]; exact h4) (by rw [g23, f23]; exact h23)
    (by rw [g0]; exact f0) (by rw [g8, f8]; exact h8) g2 g10 rec
  exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s42
    (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s43 x)).mono
    (by exact add_arith3 6 6 210 230 _ (by decide)), hpost⟩

/-- **`dequeue` of a group alone on its ring** (blocks 28, 41, 53): the head becomes 0, `g`'s
links are cleared, and no group is activated. -/
theorem deq_alone (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hn : c.g.next = c.g.addr) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h0 : Value.get 64 v[0] = c.g.addr)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (260 + ntfBound (64 - c.g.sc - 1))
      (atBlock 28 Fn.nontrivial_free.b28 v mm) o ∧ ntfSpec.post c o := by
  have hwf := hp.inv.1
  have hl := hwf.layout
  obtain ⟨hL, hpg, -, hsc⟩ := ring_alone hwf hp.hg hn
  have hgH : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  have hwA : Writable image.code mm (activeAddr c.g.sc) 8 := by
    have := hm.mem.ctxRW.2; rw [hp.codeOk] at this
    exact this.sub (activeAddr_within hsc).1 (activeAddr_within hsc).2
  have hwG : Writable image.code mm c.g.addr 16 := by
    have := (HeapInv.struct_writable hl hm.mem hgH).2; rw [hp.codeOk] at this
    exact this.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  obtain ⟨v1, s28, k28, e0, -, e2, e3, e4, -, -, e8, -, -, e23⟩ := b28_step v mm h8 h2 hsc hwA
  obtain ⟨v2, s41, k41, f0, -, f2, f3, f4, -, -, f8, -, -, f23⟩ :=
    b41_step v1 (memStore mm (activeAddr c.g.sc) (0 : BitVec 64)) (ga := c.g.addr) (act := c.g.addr)
      (by rw [e3]; exact h3) (by rw [e0]; exact h0) ((writable_memStore_iff _).2 hwG)
  rw [ite_eq_left rfl] at s41
  have hlowA : (activeAddr c.g.sc).toNat + 64 / 8 ≤ Memory.userLimit := by
    have := activeAddr_within hsc; unfold Within at this; simp only at this
    rw [ctxAddr_toNat] at this; unfold ctxSize Memory.userLimit at *; omega
  have hlowG : c.g.addr.toNat + 128 / 8 ≤ Memory.userLimit := by
    have := hl.struct_low hgH; unfold metaBytes at this; omega
  have wG16 : Within (c.g.addr, 128 / 8) (c.g.addr, metaBytes) :=
    ⟨Nat.le_refl _, by simp only [metaBytes]; omega⟩
  obtain ⟨rG, hrG, -, hwrG, -⟩ := hl.struct_within hgH
  have hdAG : NumDisjoint (activeAddr c.g.sc, 64 / 8) (c.g.addr, 128 / 8) :=
    NumDisjoint.within (activeAddr_within hsc) (Within.trans wG16 hwrG) (hl.regionsCtx rG hrG).symm
  have hA0 : memLoad (memStore (memStore mm (activeAddr c.g.sc) (0 : BitVec 64)) c.g.addr
      (0 : BitVec 128)) (activeAddr c.g.sc) 64 = 0 := by
    rw [load_store_apart hm.inj (KeptBytes.store mm _ _).space hlowA hlowG hdAG]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ hwA
  obtain ⟨v3, s53, k53, g0, -, -, g3, g4, -, g8, -, -, g23, -⟩ :=
    b53_step v2 _ (by rw [f8, e8]; exact h8) (by rw [f2, e2]; exact h2) hsc
      ((readable_memStore_iff _).2 ((readable_memStore_iff _).2
        (hm.mem.ctxRW.1.sub (activeAddr_within hsc).1 (activeAddr_within hsc).2)))
      hA0
  rw [ite_eq_left rfl] at s53
  -- the memory realises `unring H g`
  have hmem2 : HeapMem c.E (memStore (memStore mm (activeAddr c.g.sc) (0 : BitVec 64)) c.g.addr
      (0 : BitVec 128)) (unring c.H c.g) := by
    rw [unring_alone hL]; exact HeapMem.dequeueOnly hl hm.mem hm.inj hp.hg hsc hL hpg hn
  have hm2 : MidMem c (unring c.H c.g) (memStore (memStore mm (activeAddr c.g.sc) (0 : BitVec 64))
      c.g.addr (0 : BitVec 128)) := by
    refine hm.writes hp he (hl.unringed c.g) hmem2
      ((KeptBytes.store mm _ _).trans (KeptBytes.store _ _ _)) (fun w hw => ?_) (fun w hw => ?_)
    all_goals
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl
    · exact (ctx_write hp he (activeAddr_within hsc)).1
    · exact (struct_write hp he hgH (w := (c.g.addr, 128 / 8)) wG16).1
    · exact (ctx_write hp he (activeAddr_within hsc)).2
    · exact (struct_write hp he hgH (w := (c.g.addr, 128 / 8)) wG16).2
  obtain ⟨o, x, hpost⟩ := from42 hp he hall hsc hm2 (((hk.trans k28).trans k41).trans k53)
    (by rw [g3, f3, e3]; exact h3) (by rw [g4, f4, e4]; exact h4) (by rw [g23, f23, e23]; exact h23)
    (by rw [g8, f8, e8]; exact h8) rec
  exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s28
    (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s41
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s53 x))).mono
    (by exact add_arith4 8 8 8 230 260 _ (by decide)), hpost⟩

/-- **`dequeue` of a group with neighbours** (block 40, then 52 and `activate_group` 53–58 when
it heads the ring, or straight to 41): the neighbours are linked, the head moves on if it was
`g`, and the new head is activated. -/
theorem deq_multi (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hn0 : c.g.next ≠ 0) (hng : c.g.next ≠ c.g.addr) {mm : KernelData} (hm : MidMem c c.H mm)
    {v : Regs} (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h9 : Value.get 64 v[9] = c.g.next) (h0 : Value.get 64 v[0] = c.H.active c.g.sc)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (300 + ntfBound (64 - c.g.sc - 1))
      (atBlock 40 Fn.nontrivial_free.b40 v mm) o ∧ ntfSpec.post c o := by
  have hwf := hp.inv.1
  have hl := hwf.layout
  obtain ⟨hr, hsc, hpg, ⟨pm, hpm, hpma⟩, ⟨nm, hnm, hnma⟩, hhead, hmid⟩ := ring_multi hwf hp.hg hn0 hng
  have hgH : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  have hpH : c.g.prev ∈ c.H.metaAddrs ++ c.H.freeAddrs := by
    rw [← hpma]; exact List.mem_append_left _ (List.mem_map_of_mem hpm)
  have hnH : c.g.next ∈ c.H.metaAddrs ++ c.H.freeAddrs := by
    rw [← hnma]; exact List.mem_append_left _ (List.mem_map_of_mem hnm)
  have Fg := MetaFacts.of_fields fun f hf => hm.mem.fields f (HeapState.mem_fields_meta hp.hg hf)
  have wS : ∀ {a : BitVec 64}, a ∈ c.H.metaAddrs ++ c.H.freeAddrs →
      Writable image.code mm a metaBytes := fun ha => by
    have := (HeapInv.struct_writable hl hm.mem ha).2; rw [hp.codeOk] at this; exact this
  have hlowP := hl.struct_low hpH
  have hlowN := hl.struct_low hnH
  have hlowG := hl.struct_low hgH
  have wP8 : Within (c.g.prev + 8, 8) (c.g.prev, metaBytes) := struct_sub hlowP (o := 8) (n := 8) (by decide)
  have wN0 := struct_sub hlowN (o := 0) (n := 8) (by decide)
  have wG16 := struct_sub hlowG (o := 0) (n := 16) (by decide)
  have e0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a => by simp
  rw [e0] at wN0 wG16
  have hlowG8 : c.g.addr.toNat + 64 / 8 ≤ Memory.userLimit := by unfold metaBytes at hlowG; omega
  have hlowP8 : (c.g.prev + 8).toNat + 64 / 8 ≤ Memory.userLimit := by
    have := wP8.2; simp only at this; unfold metaBytes at this hlowP; omega
  have wG8 : Within (c.g.addr, 64 / 8) (c.g.addr, metaBytes) :=
    ⟨Nat.le_refl _, by unfold metaBytes; simp only; omega⟩
  have hdGP8 : NumDisjoint (c.g.addr, 64 / 8) (c.g.prev + 8, 64 / 8) :=
    NumDisjoint.within wG8 wP8 (hl.structs_disjoint hgH hpH (Ne.symm hpg))
  -- after the unlink stores (b40)
  have hX1 := HeapMem.unlinkNeighbours hl hm.mem hm.inj hpm hnm hpma hnma (g := c.g)
  have hgX1 : c.g ∈ (c.H.updMetas (setPrevOf c.g.next c.g.prev ∘ setNextOf c.g.prev c.g.next)).metas := by
    have := mem_updMetas (Φ := setPrevOf c.g.next c.g.prev ∘ setNextOf c.g.prev c.g.next) hp.hg
    rwa [unlinked_self hpg hng] at this
  have F1 := MetaFacts.of_fields fun f hf => hX1.fields f (HeapState.mem_fields_meta hgX1 hf)
  have hA1 := active_fact hX1 hsc
  have kU := (KeptBytes.store mm (c.g.prev + 8) c.g.next).trans
    (KeptBytes.store _ c.g.next c.g.prev)
  obtain ⟨v1, s40, k40, e0', e2, e3, e4, -, -, e8, -, -, e23, e1⟩ := b40_step v mm (sc := c.g.sc)
    (ga := c.g.addr) (nx := c.g.next) (pv := c.g.prev) (act := c.H.active c.g.sc) h3 h9 h8 h2 hsc
    Fg.prev.1 Fg.prev.2 ((wS hpH).sub wP8.1 wP8.2)
    ((readable_memStore_iff _).2 Fg.prev.1)
    (by rw [load_store_apart hm.inj rfl hlowG8 hlowP8 hdGP8]; exact Fg.prev.2)
    ((writable_memStore_iff _).2 ((wS hnH).sub wN0.1 wN0.2)) hA1.1 hA1.2
  have wG40 : Writable image.code (memStore (memStore mm (c.g.prev + 8) c.g.next) c.g.next c.g.prev)
      c.g.addr 16 :=
    (writable_memStore_iff _).2 ((writable_memStore_iff _).2 ((wS hgH).sub wG16.1 wG16.2))
  have wA : ∀ {mx : KernelData}, KeptBytes mm mx [] ∨ True →
      Writable image.code mm (activeAddr c.g.sc) 8 := fun _ => by
    have := hm.mem.ctxRW.2; rw [hp.codeOk] at this
    exact this.sub (activeAddr_within hsc).1 (activeAddr_within hsc).2
  have wAm := wA (mx := mm) (Or.inr trivial)
  have pW := struct_write hp he hpH (w := (c.g.prev + 8, 64 / 8)) (by exact wP8)
  have nW := struct_write hp he hnH (w := (c.g.next, 64 / 8)) (by exact wN0)
  have gW := struct_write hp he hgH (w := (c.g.addr, 128 / 8)) (by exact wG16)
  have aW := ctx_write hp he (w := (activeAddr c.g.sc, 64 / 8)) (by exact activeAddr_within hsc)
  by_cases hact : c.H.active c.g.sc = c.g.addr
  · -- `g` heads the ring: the head moves to `g->next`, which is activated
    rw [ite_eq_left hact.symm] at s40
    obtain ⟨hhd, hav0⟩ := hhead hact
    obtain ⟨v2, s52, k52, f0, -, f2, f3, f4, -, f8, -, -, f23⟩ := b52_step v1 _ (sc := c.g.sc)
      (ga := c.g.addr) (nx := c.g.next) (by rw [e3]; exact h3) (by rw [e8]; exact h8) e1 hsc
      F1.next.1 F1.next.2 ((writable_memStore_iff _).2 ((writable_memStore_iff _).2 wAm))
    obtain ⟨v3, s41, k41, g0, -, g2, g3, g4, -, -, g8, -, -, g23⟩ := b41_step v2
      (memStore (memStore (memStore mm (c.g.prev + 8) c.g.next) c.g.next c.g.prev)
        (activeAddr c.g.sc) c.g.next) (ga := c.g.addr)
      (act := c.H.active c.g.sc) (by rw [f3, e3]; exact h3) (by rw [f0, e0']; exact h0)
      ((writable_memStore_iff _).2 wG40)
    rw [ite_eq_left hact.symm] at s41
    have hY := HeapMem.dequeueHead hl hm.mem hm.inj hp.hg hpm hnm hpma hnma hpg hng hsc hhd
    have hlY := hl.dequeued c.g
    have hnmY : dequeueMeta c.g nm ∈ (dequeueState c.H c.g).metas := mem_updMetas hnm
    have hna' : (dequeueMeta c.g nm).addr = c.g.next := (dequeueMeta_shape c.g nm).addr.trans hnma
    have hav' : (dequeueMeta c.g nm).avail = 0 := (dequeueMeta_masks c.g nm).1.trans (hav0 nm hnm hnma)
    have kD := (((KeptBytes.store mm (c.g.prev + 8) c.g.next).trans
      (KeptBytes.store _ c.g.next c.g.prev)).trans (KeptBytes.store _ (activeAddr c.g.sc) c.g.next)).trans
      (KeptBytes.store _ c.g.addr (0 : BitVec 128))
    have hinjY := hm.inj.of_space kD.space
    have FY := MetaFacts.of_fields fun f hf => hY.fields f (HeapState.mem_fields_meta hnmY hf)
    have Fav := FY.avail; have Ffr := FY.freed; have Fgr := FY.group
    rw [hna'] at Fav Ffr Fgr
    have hAY := active_fact hY hsc
    rw [dequeueState_active, hhd] at hAY
    obtain ⟨v4, s53, k53, -, -, h2', h3', h4', -, h8', -, -, h23', h6'⟩ := b53_step v3 _ (sc := c.g.sc)
      (by rw [g8, f8, e8]; exact h8) (by rw [g2, f2, e2]; exact h2) hsc hAY.1 hAY.2
    rw [ite_eq_right hn0] at s53
    obtain ⟨v5, s54, k54, -, i2, i3, i4, i6, -, i8, -, -, i23⟩ := b54_step v4 _ h6'
      Fav.1 (Fav.2.trans hav')
    have hab := group_byte hY hnmY
    obtain ⟨v6, s56, k56, -, j3, j4, j6, j8, j23, j7, j9, j10⟩ := b56_step v5 _ (hd := c.g.next)
      (gp := (dequeueMeta c.g nm).group) (ab := (dequeueMeta c.g nm).activeByte)
      (by rw [i6]; exact h6') Fgr.1 Fgr.2 hab.1 hab.2
    obtain ⟨hwF, hlineF⟩ := freed_ok hlY hY hnmY
    rw [hna', hp.codeOk] at hwF; rw [hna'] at hlineF
    obtain ⟨v7, s57, k57, l3, l4, l6, l8, l10, l23, l2⟩ := b57_step v6 _ (hd := c.g.next)
      (fr := (dequeueMeta c.g nm).freed) (na := ~~~(actMask (dequeueMeta c.g nm)))
      (by rw [j6, i6]; exact h6') j9 j7 Ffr.1 Ffr.2 hwF hlineF
    have hw24 : Writable image.code (memStore (memStore (memStore (memStore (memStore mm
        (c.g.prev + 8) c.g.next) c.g.next c.g.prev) (activeAddr c.g.sc) c.g.next) c.g.addr
        (0 : BitVec 128)) (c.g.next + 28)
        ((dequeueMeta c.g nm).freed &&& ~~~(actMask (dequeueMeta c.g nm)))) (c.g.next + 24) 4 := by
      apply (writable_memStore_iff _).2
      have := (HeapInv.struct_writable hlY hY (List.mem_append_left _ (List.mem_map_of_mem hnmY))).2
      rw [hna', hp.codeOk] at this
      have w24 : Within (c.g.next + 24, 4) (c.g.next, metaBytes) := struct_sub hlowN (o := 24) (n := 4) (by decide)
      exact this.sub w24.1 w24.2
    obtain ⟨v8, s58, k58, -, -, -, m3, m4, -, -, m8, -, m23⟩ := b58_step v7 _ (hd := c.g.next)
      (fr := (dequeueMeta c.g nm).freed) (ac := actMask (dequeueMeta c.g nm))
      (by rw [l6, j6, i6]; exact h6') (by rw [l10]; exact j10) l2 hw24
    -- the memory realises `unring H g`
    have hA := HeapMem.activate hlY hY hinjY hnmY
    rw [hna', BitVec.and_comm (dequeueMeta c.g nm).freed (actMask _)] at hA
    have hU : unring c.H c.g = (dequeueState c.H c.g).updMetas (activateMeta c.g.next) := by
      have h1 : (dequeueState c.H c.g).active c.g.sc = c.g.next := by rw [dequeueState_active, hhd]
      unfold unring; rw [if_pos hr, if_pos ⟨hact, by rw [h1]; exact hn0⟩, h1]
    have w28 := struct_write hp he hnH (w := (c.g.next + 28, 32 / 8))
      (by exact struct_sub hlowN (o := 28) (n := 4) (by decide))
    have w24 := struct_write hp he hnH (w := (c.g.next + 24, 32 / 8))
      (by exact struct_sub hlowN (o := 24) (n := 4) (by decide))
    have hm2 := hm.writes hp he (hl.unringed c.g) (by rw [hU]; exact hA)
      ((kD.trans (KeptBytes.store _ (c.g.next + 28)
        ((dequeueMeta c.g nm).freed &&& ~~~(actMask (dequeueMeta c.g nm))))).trans
        (KeptBytes.store _ (c.g.next + 24) (actMask (dequeueMeta c.g nm) &&& (dequeueMeta c.g nm).freed)))
      (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
        · exact pW.1
        · exact nW.1
        · exact aW.1
        · exact gW.1
        · exact w28.1
        · exact w24.1)
      (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
        · exact pW.2
        · exact nW.2
        · exact aW.2
        · exact gW.2
        · exact w28.2
        · exact w24.2)
    obtain ⟨o, x, hpost⟩ := from42 hp he hall hsc hm2
      ((((((((hk.trans k40).trans k52).trans k41).trans k53).trans k54).trans k56).trans k57).trans k58)
      (by rw [m3, l3, j3, i3, h3', g3, f3, e3]; exact h3)
      (by rw [m4, l4, j4, i4, h4', g4, f4, e4]; exact h4)
      (by rw [m23, l23, j23, i23, h23', g23, f23, e23]; exact h23)
      (by rw [m8, l8, j8, i8, h8', g8, f8, e8]; exact h8) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s40
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s52
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s41
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s53
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s54
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s56
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s57
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s58 x)))))))).mono
      (by exact arith8 _), hpost⟩
  · -- `g` is not the head
    rw [ite_eq_right (fun h => hact h.symm)] at s40
    obtain ⟨v2, s41, k41, g0, -, -, g3, g4, -, -, g8, -, -, g23⟩ := b41_step v1 _ (ga := c.g.addr)
      (act := c.H.active c.g.sc) (by rw [e3]; exact h3) (by rw [e0']; exact h0) wG40
    rw [ite_eq_right (fun h => hact h.symm)] at s41
    have hY := HeapMem.dequeueMid hl hm.mem hm.inj hp.hg hpm hnm hpma hnma hpg hng (hmid hact)
    have hU : unring c.H c.g = dequeueState c.H c.g := by
      unfold unring; rw [if_pos hr, if_neg (fun h => hact h.1)]
    have hm2 : MidMem c (unring c.H c.g) (memStore (memStore (memStore mm (c.g.prev + 8) c.g.next)
        c.g.next c.g.prev) c.g.addr (0 : BitVec 128)) := by
      refine hm.writes hp he (hl.unringed c.g) (by rw [hU]; exact hY)
        (((KeptBytes.store mm _ _).trans (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _))
        (fun w hw => ?_) (fun w hw => ?_)
      all_goals
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with (rfl | rfl) | rfl
      · exact pW.1
      · exact nW.1
      · exact gW.1
      · exact pW.2
      · exact nW.2
      · exact gW.2
    obtain ⟨o, x, hpost⟩ := from42 hp he hall hsc hm2 ((hk.trans k40).trans k41)
      (by rw [g3, e3]; exact h3) (by rw [g4, e4]; exact h4) (by rw [g23, e23]; exact h23)
      (by rw [g8, e8]; exact h8) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s40
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s41 x)).mono
      (by exact add_arith3 8 8 230 300 _ (by decide)), hpost⟩

end Mid

end Ntf

end ProvableZdr.Mallocng
