import ProvableZdr.Llama2c.Parts.Tokenizer.FileNtfFrame.Release

/-!
At block 64 the recursive call starts 32 bytes below the current entry. The enclosing
slot supplies the strict class increase, so its entire write window fits in the caller’s.
After the child returns, its writes compose with the spill and the heap stores.
-/

namespace ProvableZdr.Mallocng.Ntf.FileFrame

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

/-- `nontrivial_free` restricted to the classes with `64 - sc < n`: the induction's
hypothesis. -/
def ntfSpecLt (n : Nat) : FnSpec KernelData where
  Ctx := NtfCtx
  pre c args m := NtfPre c args m ∧ 64 - c.g.sc < n
  post := ntfSpec.post

section Mid

variable {c : NtfCtx} (hp : NtfPre c c.call.args c.call.mem) (he : Entry c c.call.args c.call.mem)
include hp he

theorem stack_low : c.fileStack.1.toNat + c.fileStack.2 ≤ Memory.userLimit := by
  have hs := he.stk
  have := hp.stackHigh; have := hp.stackLow
  unfold NtfCtx.fileStack at hs ⊢; simp only at hs ⊢; omega

omit he in
theorem stack_apart_fieldsOf {Y : HeapState} (hl : HeapLayout c.E Y) (hreg : Y.regions = c.H.regions)
    {w : Range} (hw : Within w c.fileStack) : ∀ f ∈ Y.fields, NumDisjoint f.range w :=
  hl.apart_fields
    (fun f hf => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw
      (hp.stackFields f (static_mem_fields hf)))
    (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw hp.stackCtx.symm)
    (fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw
      (hp.stackRegions r (hreg ▸ hr)))

theorem stack_apart_foot {w : Range} (hw : Within w c.fileStack) :
    ∀ r ∈ c.H.footprint, NumDisjoint r w := by
  intro r hr
  unfold HeapState.footprint at hr
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with (rfl | ⟨a, ha, rfl⟩) | ⟨y, hy, rfl⟩
  · exact stack_ctx hp hw
  · exact stack_struct hp hw (List.mem_append.2 ha)
  · obtain ⟨r, hr, -, hwr, -⟩ := group_region he.wf.layout hy
    exact NumDisjoint.within hwr hw (hp.stackRegions r hr)

/-- **A store into the stack scratch** keeps `MidMem`. -/
theorem MidMem.stackStore {X : HeapState} {mm : KernelData} (hm : MidMem c X mm)
    (hreg : X.regions = c.H.regions) {x : BitVec 64} {n : Nat} (val : BitVec n)
    (hx : Within (x, n / 8) c.fileStack) (hapart : NumDisjoint (x, n / 8) (c.call.rsp - 8, 16)) :
    MidMem c X (memStore mm x val) := by
  have hsl := stack_low hp he
  refine hm.store hp he hm.lay val
    (hm.mem.frame hm.inj (KeptBytes.store mm x val) fun w hw => ?_)
    List.mem_cons_self hx hsl hapart
  rw [List.mem_singleton] at hw; subst hw
  exact ⟨by unfold Within at hx; simp only at hx ⊢; omega, stack_apart_fieldsOf hp hm.lay hreg hx⟩

set_option maxHeartbeats 400000 in
/-- **The nested `free_group`** (blocks 45, 63, `get_meta`, 64, the recursive call, 65, then
`free_meta`): `g`'s slot `s` in the enclosing group `p` is freed by the recursive call, which
`rec` covers (a larger class), then `g`'s meta is freed. -/
theorem nested_tail (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hmap : c.g.maplen = 0) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (200 + ntfBound (64 - c.g.sc - 1))
      (atBlock 45 Fn.nontrivial_free.b45 v mm) o ∧ ntfSpec.post c o := by
  have hwf := hp.inv.1
  have hl := hwf.layout
  -- the enclosing slot and meta
  obtain ⟨s, hs, hocc, hptr, p0, hp0, hpo, hlt, geom, pY, hpX, hsh, hav, hfr⟩ :=
    enclosing hwf hp.hg hmap
  have hpY : pY ∈ (unring c.H c.g).metas := (List.mem_filter.1 hpX).1
  have hsY : s ∈ (unring c.H c.g).slots := by rw [(unring_parts c.H c.g).2.2.2.2]; exact hs
  have geomY : SlotGeom pY s := SlotGeom.congr hsh (by rw [hav]; exact geom.availClear)
    (by rw [hfr]; exact geom.freedClear) geom
  have hscY : pY.sc = p0.sc := by unfold Meta.sc; rw [hsh.word]
  have hYreg : (unring c.H c.g).regions = c.H.regions := (unring_parts c.H c.g).2.2.2.1
  have hlX : HeapLayout c.E (dropMeta (unring c.H c.g) c.g) := (hl.unringed c.g).dropped c.g
  have hXreg : (dropMeta (unring c.H c.g) c.g).regions = c.H.regions := hYreg
  have kX : NtfKeeps c.H (dropMeta (unring c.H c.g) c.g) :=
    (NtfKeeps.unring c.H c.g).trans (NtfKeeps.dropMeta _ c.g)
  -- stack arithmetic
  have hge := rsp_ge hp he
  have hlen := he.len
  have hlow := hp.stackLow
  have hhigh := hp.stackHigh
  have e8 := he.rsp8
  have hsp : (c.call.rsp - 24).toNat = c.call.rsp.toNat - 24 :=
    rsp_sub_toNat (a := c.call.rsp) (k := 24) (by omega)
  have esp8 : c.call.rsp - 24 - 8 = c.call.rsp - BitVec.ofNat 64 32 := by bv_omega
  have hsp8 : (c.call.rsp - 24 - 8).toNat = c.call.rsp.toNat - 32 := by
    rw [esp8]; exact rsp_sub_toNat (by omega)
  have hsl := stack_low hp he
  have wsp : Within (c.call.rsp - 24, 16) c.fileStack :=
    stack_within hp he (by rw [hsp]; omega) (by rw [hsp]; omega)
  have wsp8 : Within (c.call.rsp - 24 - 8, 8) c.fileStack :=
    stack_within hp he (by rw [hsp8]; omega) (by rw [hsp8]; omega)
  have apsp : NumDisjoint (c.call.rsp - 24, 16) (c.call.rsp - 8, 16) := by
    unfold NumDisjoint; simp only; rw [hsp, e8]; omega
  have apsp8 : NumDisjoint (c.call.rsp - 24 - 8, 8) (c.call.rsp - 8, 16) := by
    unfold NumDisjoint; simp only; rw [hsp8, e8]; omega
  have halign : (c.call.rsp - 24).toNat % 16 = 0 := by rw [hsp]; have := hp.rspAlign; omega
  have wrS : ∀ {x : Range}, Within x c.fileStack → Writable image.code c.call.mem x.1 x.2 :=
    fun hx => hp.codeOk ▸ hp.stackRW.2.sub hx.1 hx.2
  have rdS : ∀ {x : Range}, Within x c.fileStack → Readable c.call.mem x.1 x.2 :=
    fun hx => hp.stackRW.1.sub hx.1 hx.2
  -- block 45: no mapping
  obtain ⟨g', hg', hgs⟩ := g_unring hp he
  have F := MetaFacts.of_fields fun f hf => hm.mem.fields f (HeapState.mem_fields_meta hg' hf)
  have hw1 : Readable mm (c.g.addr + 32) 8 := hgs.addr ▸ F.word.1
  have hw2 : memLoad mm (c.g.addr + 32) 64 = c.g.word := hgs.word ▸ hgs.addr ▸ F.word.2
  obtain ⟨v1, s45, k45, e0, -, e2, e3, e4, -, -, -, -, -, e23⟩ := b45_step v mm h3 hw1 hw2
  rw [ite_eq_left (show c.g.word.toNat / 4096 = 0 from hmap)] at s45
  -- block 63: spill, call `get_meta(g->mem)`
  obtain ⟨A, s63, hA4, hA7, hA9, hA3, k63⟩ := b63_call v1 mm (ga := c.g.addr)
    (sp := c.call.rsp - 24) (gp := c.g.group) (by rw [e3]; exact h3) (by rw [e4]; exact h4)
    (hgs.addr ▸ F.group.1) (hgs.group ▸ hgs.addr ▸ F.group.2) (hm.kept.writable (wrS wsp))
    halign ((writable_memStore_iff _).2 (hm.kept.writable (wrS wsp8)))
  have hm63a := hm.stackStore hp he hYreg (Value.get 128 v1[23]) wsp apsp
  have hm63 := hm63a.stackStore hp he hYreg ret63 wsp8 apsp8
  have sv : SlotView (memStore (memStore mm (c.call.rsp - 24) (Value.get 128 v1[23]))
      (c.call.rsp - 24 - 8) ret63) (unring c.H c.g).ctx.secret pY s.ptr s.idx s.offset s.hdr :=
    slotView_of hm63.lay hm63.mem hpY hsY geomY
      (by rw [hscY]; exact (hwf.metaOk p0 hp0).2.1) (by rw [hsh.group]; exact (hwf.groupOk p0 hp0).1)
  have hret63 : memLoad (memStore (memStore mm (c.call.rsp - 24) (Value.get 128 v1[23]))
      (c.call.rsp - 24 - 8) ret63) (c.call.rsp - 24 - 8) 64 = ret63 :=
    memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      ((writable_memStore_iff _).2 (hm.kept.writable (wrS wsp8)))
  have hspill : memLoad (memStore (memStore mm (c.call.rsp - 24) (Value.get 128 v1[23]))
      (c.call.rsp - 24 - 8) ret63) (c.call.rsp - 24) 128 = Value.get 128 v1[23] := by
    rw [load_store_apart hm63a.inj rfl (by rw [hsp]; omega) (by rw [hsp8]; omega)
      (by unfold NumDisjoint; simp only; rw [hsp, hsp8]; omega)]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (hm.kept.writable (wrS wsp))
  generalize hv23 : Value.get 128 v1[23] = val23 at s63 hm63a hm63 sv hret63 hspill
  generalize hM : memStore (memStore mm (c.call.rsp - 24) val23) (c.call.rsp - 24 - 8) ret63 = mm63
    at s63 hm63 sv hret63 hspill
  let cg : GetMetaCtx := ⟨⟨A, mm63⟩, (unring c.H c.g).ctx.secret, pY, s.idx, s.offset, s.hdr⟩
  have hcgret : cg.call.ret = ret63 := by
    show memLoad _ (Value.get 64 A[4]) 64 = ret63; rw [hA4]; exact hret63
  have pre1 : getMetaSpec.pre cg A cg.call.mem := by
    refine ⟨⟨rfl, rfl⟩, ⟨?_, by rw [hcgret]; exact ret63_low⟩, ?_⟩
    · show Readable _ (Value.get 64 A[4]) 8; rw [hA4]; exact hm63.kept.readable (rdS wsp8)
    · show SlotView _ _ _ (Value.get 64 A[7]) _ _ _; rw [hA7, ← hptr]; exact sv
  obtain ⟨o1, post1, resume1⟩ := StepsLe.call get_meta_within func_nontrivial_free s63 pre1
  obtain ⟨⟨htag1, hsp1, hcs1⟩, hst1, hv0, hv9, -, -⟩ := post1
  have accept1 : Frame.accepts (some ⟨64, ret63⟩) o1.tag = true := by
    rw [htag1]; exact Frame.accepts_self _ _ (by rw [hcgret])
  have r1 := resume1 _ accept1 (enter64 o1.values o1.store)
  have hst1' : o1.store = mm63 := hst1
  rw [hst1'] at r1
  have F63 := MetaFacts.of_fields fun f hf => hm63.mem.fields f (HeapState.mem_fields_meta hg' hf)
  -- block 64: clear `g->mem->meta`, call `nontrivial_free(p, idx)`
  have h3o : Value.get 64 o1.values[3] = c.g.addr := by
    show word o1.values 3 = _; rw [hcs1.1]; show Value.get 64 A[3] = _; rw [hA3, e3]; exact h3
  have h4o : Value.get 64 o1.values[4] = c.call.rsp - 24 := by
    show word o1.values 4 = _; rw [hsp1]; show Value.get 64 A[4] + 8 = _; rw [hA4, BitVec.sub_add_cancel]
  obtain ⟨rg, hrg, ⟨og, hko⟩, hwg, hrgl⟩ := group_region hl hp.hg
  have wG : Writable image.code mm63 c.g.group 8 := by
    have := (hm63.mem.rw rg (by rw [hYreg]; exact hrg) (by rw [hko]; rfl)).2
    rw [hp.codeOk] at this; exact this.sub hwg.1 hwg.2
  obtain ⟨A', s64, hA'4, hA'7, hA'6, hA'3, k64⟩ := b64_call o1.values _ (ga := c.g.addr)
    (sp := c.call.rsp - 24) (gp := c.g.group) (pa := pY.addr) (hb := s.hdr) h3o h4o
    (by rw [hv9]; exact hA9) hv0 (by rw [← hptr]; exact sv.hdr3.1) (by rw [← hptr]; exact sv.hdr3.2)
    (hgs.addr ▸ F63.group.1) (hgs.group ▸ hgs.addr ▸ F63.group.2) wG
    ((writable_memStore_iff _).2 (hm63.kept.writable (wrS wsp8)))
  -- the callee's precondition
  have hns := noSlots_of_hall hwf hp.hg hp.idxLe hp.availClear hp.freedClear hp.transit hall
  have hX1 := hm63.mem.dropped c.g
  have hX2 := HeapMem.headerStore hwf hp.hg hX1 hm63.inj (0 : BitVec 64)
  have kS := (KeptBytes.store mm63 c.g.group (0 : BitVec 64)).trans
    (KeptBytes.store _ (c.call.rsp - 24 - 8) ret64)
  have hinj64 := hm63.inj.of_space kS.space
  have hinjG := hm63.inj.of_space (KeptBytes.store mm63 c.g.group (0 : BitVec 64)).space
  have hX3 := hX2.frame hinjG (KeptBytes.store _ (c.call.rsp - 24 - 8) ret64) fun w hw => by
    rw [List.mem_singleton] at hw; subst hw
    exact ⟨by unfold Within at wsp8; simp only at wsp8 ⊢; omega,
      stack_apart_fieldsOf hp hlX hXreg wsp8⟩
  have hret64 : memLoad (memStore (memStore mm63 c.g.group (0 : BitVec 64))
      (c.call.rsp - 24 - 8) ret64) (c.call.rsp - 24 - 8) 64 = ret64 :=
    memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      ((writable_memStore_iff _).2 (hm63.kept.writable (wrS wsp8)))
  have hgsc : c.g.sc < 64 := by rcases (hwf.metaOk c.g hp.hg).2.1 with h | h <;> omega
  let c' : NtfCtx := ⟨⟨A', memStore (memStore mm63 c.g.group (0 : BitVec 64))
      (c.call.rsp - 24 - 8) ret64⟩, c.E, dropMeta (unring c.H c.g) c.g, pY, s.idx⟩
  have hA'4w : word A' 4 = c.call.rsp - 24 - 8 := hA'4
  have hrsp' : c'.call.rsp = c.call.rsp - 24 - 8 := hA'4
  have cap : 32 + c'.fileDepth ≤ c.fileDepth :=
    Free.ntfWriteDepth_parent hwf hp.hg hmap (hscY.symm ▸ hlt : c.g.sc < pY.sc)
  have hst' : (c'.call.rsp - BitVec.ofNat 64 c'.fileDepth).toNat =
      c.call.rsp.toNat - 32 - c'.fileDepth := by
    rw [hrsp', rsp_sub_toNat (by rw [hsp8]; omega), hsp8]
  have wst' : Within c'.fileStack c.fileStack := by
    have hs0 : (c.call.rsp - BitVec.ofNat 64 c.fileDepth).toNat = c.call.rsp.toNat - c.fileDepth :=
      he.stk
    show (c.call.rsp - BitVec.ofNat 64 c.fileDepth).toNat ≤
        (c'.call.rsp - BitVec.ofNat 64 c'.fileDepth).toNat ∧
      (c'.call.rsp - BitVec.ofNat 64 c'.fileDepth).toNat + (c'.fileDepth + 8) ≤
        (c.call.rsp - BitVec.ofNat 64 c.fileDepth).toNat + (c.fileDepth + 8)
    rw [hst', hs0]; omega
  have wrE : ∀ {x : Range}, Within x c.fileStack → Writable c.E.code c.call.mem x.1 x.2 :=
    fun hx => hp.stackRW.2.sub hx.1 hx.2
  have pre' : (ntfSpecLt (64 - c.g.sc)).pre c' A' c'.call.mem := by
    refine show NtfPre c' A' c'.call.mem ∧ 64 - pY.sc < 64 - c.g.sc from ⟨?_, ?_⟩
    · exact
      { holds := ⟨rfl, rfl⟩
        inj := hinj64
        inv := ⟨HeapWF.release hwf hp.hg hns, hX3⟩
        hg := hpX
        rdi := hA'7
        rsi := by
          show (word A' 6).setWidth 32 = _
          rw [show word A' 6 = _ from hA'6]; exact hdr_idx32 s.hdr geom.hdrIdx
        idxLe := geomY.idxLe
        availClear := geomY.availClear
        freedClear := geomY.freedClear
        transit := fun s' hs' ho hi => by
          have hs'H : s' ∈ c.H.slots := slots_release_sub hwf hp.hg hs'
          have hkey : (s'.owner, s'.idx) = (s.owner, s.idx) := by rw [ho, hi, hsh.addr, hpo]
          have := inj_of_nodup_map hwf.slotKeys hs'H hs hkey
          subst this
          have := (List.mem_filter.1 hs').2
          simp [hocc] at this
        stackLow := by rw [hrsp', hsp8]; omega
        stackHigh := by show (word A' 4).toNat + 8 ≤ _; rw [hA'4w, hsp8]; omega
        stackRW := ⟨kS.readable (hm63.kept.readable (rdS wst')),
          kS.writable (hm63.kept.writable (wrE wst'))⟩
        retOk := by
          show (memLoad (memStore (memStore mm63 c.g.group (0 : BitVec 64)) (c.call.rsp - 24 - 8)
            ret64) (word A' 4) 64).toNat < _
          rw [hA'4w, hret64]; exact ret64_low
        codeOk := hp.codeOk
        stackFields := stack_apart_fieldsOf hp hlX hXreg wst'
        stackCtx := NumDisjoint.within wst' ⟨Nat.le_refl _, Nat.le_refl _⟩ hp.stackCtx
        stackRegions := fun r hr => by
          have hr' : r ∈ (dropMeta (unring c.H c.g) c.g).regions := hr
          rw [hXreg] at hr'
          exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ wst' (hp.stackRegions r hr')
        rspAlign := by
          show (word A' 4).toNat % 16 = 8; rw [hA'4w, hsp8]; have := hp.rspAlign; omega }
    · rw [hscY]; omega
  -- the recursive call
  obtain ⟨o2, post2, resume2⟩ := StepsLe.call rec func_nontrivial_free s64 pre'
  obtain ⟨⟨htag2, hsp2, hcs2⟩, H'', mi, hrec, hmem2, hmi1, hmi2, hk2⟩ := post2
  have hc'ret : c'.call.ret = ret64 := by
    show memLoad _ (word A' 4) 64 = ret64; rw [hA'4w]; exact hret64
  have accept2 : Frame.accepts (some ⟨64, ret64⟩) o2.tag = true := by
    rw [htag2]; exact Frame.accepts_self _ _ (by rw [hc'ret])
  have r2 := resume2 _ accept2 (enter65 o2.values o2.store)
  -- block 65: reload the spilled pair
  have h4o2 : word o2.values 4 = c.call.rsp - 24 := by
    rw [hsp2]; show word A' 4 + 8 = _; rw [hA'4w, BitVec.sub_add_cancel]
  have hA'3w : word A' 3 = word o1.values 3 := by unfold word; rw [hA'3]
  have hrd2 : Readable o2.store (c.call.rsp - 24) 16 :=
    hk2.readable (kS.readable (hm63.kept.readable (rdS wsp)))
  obtain ⟨v5, s65, k65, f0, f2, f3, f4, f23⟩ := b65_step o2.values o2.store h4o2 hrd2 halign
  -- the memory after the recursive call
  have kM := ((KeptBytes.store mm63 c.g.group (0 : BitVec 64)).trans
    (KeptBytes.store _ (c.call.rsp - 24 - 8) ret64)).trans hk2
  have kX2 : NtfKeeps c.H H'' := kX.trans hrec.keeps
  have hgfoot : (c.g.group, 8) ∈ c.H.footprint := group_in_foot hp.hg
  have hgl : c.g.group.toNat + 8 ≤ Memory.userLimit := foot_low hl _ hgfoot
  have hfootX : ∀ r ∈ (dropMeta (unring c.H c.g) c.g).footprint, r ∈ c.H.footprint := foot_keeps kX
  have hst'hi : c'.fileStack.1.toNat + c'.fileStack.2 = c.call.rsp.toNat - 24 := by
    show (c'.call.rsp - BitVec.ofNat 64 c'.fileDepth).toNat + (c'.fileDepth + 8) = _
    rw [hst']; omega
  -- a window of the stack at or above `rsp - 24` misses every write of block 64 and the callee
  have apartW : ∀ x : Range, Within x c.fileStack → c.call.rsp.toNat - 24 ≤ x.1.toNat →
      ∀ w ∈ [(c.g.group, 64 / 8)] ++ [(c.call.rsp - 24 - 8, 64 / 8)] ++
        (c'.fileStack :: (dropMeta (unring c.H c.g) c.g).footprint),
        w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint x w := by
    intro x hx hxl w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | hw
    · exact ⟨hgl, (stack_apart_foot hp he hx _ hgfoot).symm⟩
    · refine ⟨by simp only; rw [hsp8]; omega, ?_⟩
      unfold NumDisjoint; simp only; rw [hsp8]; omega
    · refine ⟨by show _ + _ ≤ _; rw [hst'hi]; omega, ?_⟩
      unfold NumDisjoint; exact Or.inr (by show _ + _ ≤ _; rw [hst'hi]; exact hxl)
    · exact ⟨foot_low hl _ (hfootX _ hw), (stack_apart_foot hp he hx _ (hfootX _ hw)).symm⟩
  have hinj2 : AllInjective o2.store := hm63.inj.of_space kM.space
  have wpush : Within (c.call.rsp - 8, 8) c.fileStack := (slots_within hp he).1
  have wret : Within (c.call.rsp, 8) c.fileStack := (slots_within hp he).2
  have hmid2 : MidMem c H'' o2.store := by
    refine ⟨NtfRel.layout hlX hrec, hmem2, hinj2, hm63.kept.absorb kM fun w hw => ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | rfl | hw
      · exact ⟨_, List.mem_cons_of_mem _ hgfoot, Nat.le_refl _, Nat.le_refl _, hgl⟩
      · exact ⟨_, List.mem_cons_self, wsp8.1, wsp8.2, hsl⟩
      · exact ⟨_, List.mem_cons_self, wst'.1, wst'.2, hsl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (hfootX _ hw), Nat.le_refl _, Nat.le_refl _,
          foot_low hl _ (hfootX _ hw)⟩
    · rw [kM.load_disj hm63.inj (by rw [e8]; omega) (apartW _ wpush (by rw [e8]; omega))]
      exact hm63.push
    · rw [kM.load_disj hm63.inj (by show c.call.rsp.toNat + 8 ≤ _; omega)
        (apartW _ wret (by show c.call.rsp.toNat - 24 ≤ c.call.rsp.toNat; omega))]
      exact hm63.ret
  have hspill2 : memLoad o2.store (c.call.rsp - 24) 128 = val23 := by
    rw [kM.load_disj hm63.inj (by show (c.call.rsp - 24).toNat + 16 ≤ _; rw [hsp]; omega)
      (apartW _ wsp (by show _ ≤ (c.call.rsp - 24).toNat; rw [hsp]; exact Nat.le_refl _))]
    exact hspill
  -- `free_meta(g)`
  have hgH : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  have hk5 : NKeep c.call.args v5 :=
    ((((((hk.trans k45).trans k63).trans (NKeep.of_saved hcs1)).trans k64).trans
      (NKeep.of_saved hcs2)).trans k65)
  have g3 : word v5 3 = c.g.addr := by
    unfold word; rw [f3]; show word o2.values 3 = _; rw [hcs2.1]; show word A' 3 = _
    rw [hA'3w]; exact h3o
  have g4 : word v5 4 = c.call.rsp - 24 := by unfold word; rw [f4]; exact h4o2
  have g23 := (show memLoad o2.store (c.call.rsp - 24) 128 = pairOf c.g.addr by
    rw [hspill2, ← hv23, e23]; exact h23)
  have hiss := issued_keeps kX2 (hl.issued c.g.addr hgH)
  have hnot : c.g.addr ∉ H''.metaAddrs ++ H''.freeAddrs :=
    fun hm' => notin_release hl hp.hg (hrec.keeps.addrs _ hm')
  have hlink : ∀ f0 fs, H''.frees = f0 :: fs → f0.prev = H''.freeAddrs.getLastD 0 :=
    NtfRel.freeHeadOk (freeHeadOk_release hwf c.g) hrec
  obtain ⟨o, x50, hret, hmemQ, ho0, ho2, hkept⟩ :=
    freeMeta_tail hp he hmid2 hk5 g3 g4 (f23.trans g23) hiss hnot kX2.addrs hlink
  -- the step count
  have hB : ntfBound (64 - pY.sc) ≤ ntfBound (64 - c.g.sc - 1) := by
    unfold ntfBound; rw [hscY]; omega
  have r1' : StepsLe image 120 _ _ := r1.mono (Nat.le_of_ble_eq_true rfl)
  have r2' : StepsLe image (10 + (ntfBound (64 - c.g.sc - 1) + 1)) _ _ :=
    r2.mono (Nat.add_le_add (Nat.le_of_ble_eq_true rfl) (Nat.add_le_add_right hB 1))
  have x45 : ExecWithin image (200 + ntfBound (64 - c.g.sc - 1))
      (atBlock 45 Fn.nontrivial_free.b45 v mm) o :=
    (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s45
      (r1'.exec (r2'.exec (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide)
        s65 x50)))).mono (by exact nest_arith _)
  have hw0 : word o.values 0 = mi.1 := by
    have : word o.values 0 = word o2.values 0 := by unfold word; rw [ho0, f0]
    rw [this]; exact hmi1
  have hw2 : word o.values 2 = mi.2 := by
    have : word o.values 2 = word o2.values 2 := by unfold word; rw [ho2, f2]
    rw [this]; exact hmi2
  have hrel : NtfRel c.H c.g c.idx (freeQueue H'' c.g.addr) mi :=
    NtfRel.releaseNested hp.hg hall hmap hs hocc hpX (hsh.addr.trans hpo) hrec
  refine ⟨o, x45, ?_⟩
  exact (⟨hret, freeQueue H'' c.g.addr, mi, hrel, hmemQ, hw0, hw2, hkept⟩ : c.call.Returns o ∧
    ∃ H' mi, NtfRel c.H c.g c.idx H' mi ∧ HeapMem c.E o.store H' ∧ word o.values 0 = mi.1 ∧
      word o.values 2 = mi.2 ∧ KeptBytes c.call.mem o.store (c.fileStack :: c.H.footprint))

/-- **`free_group`** from block 45, mapped or nested. -/
theorem from45 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (200 + ntfBound (64 - c.g.sc - 1))
      (atBlock 45 Fn.nontrivial_free.b45 v mm) o ∧ ntfSpec.post c o := by
  by_cases hmap : c.g.maplen = 0
  · exact nested_tail hp he hall hmap hm hk h3 h4 h23 rec
  · obtain ⟨o, x, hpost⟩ := mapped_tail hp hall hmap hm hk h3 h4 h23 h0
    exact ⟨o, x.mono (by omega), hpost⟩

/-- **The usage update** (block 44, `ctx.usage_by_class[sc] -= cnt`), then `free_group`. -/
theorem from44 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) (h8 : Value.get 64 v[8] = ctxAddr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx)
    (rec : SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc))
      (fun c' => ntfBound (64 - c'.g.sc))) :
    ∃ o, ExecWithin image (210 + ntfBound (64 - c.g.sc - 1))
      (atBlock 44 Fn.nontrivial_free.b44 v mm) o ∧ ntfSpec.post c o := by
  have hlast : c.g.lastIdx < 32 := (hp.inv.1.metaOk c.g hp.hg).1
  obtain ⟨v1, s44, k44, e0, -, e3, e4, -, -, -, -, -, e23⟩ := b44_step v mm h8 h2 h10 hsc hlast
    (ctxScratch_writable hp hm (by omega))
  have hm1 := hm.scratch hp he (off := 0x1d0 + 8 * c.g.sc) (by omega) (by omega)
    (memLoad mm (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * c.g.sc)) 64 -
      BitVec.ofNat 64 (c.g.lastIdx + 1))
  obtain ⟨o, x, hpost⟩ := from45 hp he hall hm1 (hk.trans k44) (by rw [e3]; exact h3)
    (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e0]; exact h0) rec
  exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 10) (by decide) (by decide) s44 x).mono
    (by exact add_arith 10 200 _), hpost⟩

end Mid

end ProvableZdr.Mallocng.Ntf.FileFrame
