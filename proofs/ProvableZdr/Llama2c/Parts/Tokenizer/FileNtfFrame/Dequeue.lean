import ProvableZdr.Llama2c.Parts.Tokenizer.FileNtfFrame.Nested

/-!
Carry the refined frame through unlinking an empty group before its release.
-/

namespace ProvableZdr.Mallocng.Ntf.FileFrame

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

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
      unfold unring; rw [ite_eq_left hr, ite_eq_left ⟨hact, by rw [h1]; exact hn0⟩, h1]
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
      unfold unring; rw [ite_eq_left hr, ite_eq_right (fun h => hact h.1)]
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

end ProvableZdr.Mallocng.Ntf.FileFrame
