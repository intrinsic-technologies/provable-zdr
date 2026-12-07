import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFileSpec

/-!
The entry, push, keep, and requeue portions of `NontrivialFree` with the actual write
window. The register, heap, and instruction-step lemmas come from the allocator proof.
-/

namespace ProvableZdr.Mallocng.Ntf.FileFrame

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

def _root_.ProvableZdr.Mallocng.NtfCtx.fileDepth (c : NtfCtx) : Nat := Free.ntfWriteDepth c.g

/-- The stack scratch, the return address included. -/
def _root_.ProvableZdr.Mallocng.NtfCtx.fileStack (c : NtfCtx) : Range :=
  (c.call.rsp - BitVec.ofNat 64 c.fileDepth, c.fileDepth + 8)

/-- **The precondition**: the heap invariant, `g` in use, slot `idx` in transit, and stack
scratch apart from the heap. -/
structure NtfPre (c : NtfCtx) (args : Regs) (m : KernelData) : Prop where
  holds : c.call.Holds args m
  inj : AllInjective m
  inv : HeapWF c.E c.H ∧ HeapMem c.E m c.H
  hg : c.g ∈ c.H.metas
  rdi : word args 7 = c.g.addr
  rsi : (word args 6).setWidth 32 = BitVec.ofNat 32 c.idx
  idxLe : c.idx ≤ c.g.lastIdx
  availClear : c.g.avail.getLsbD c.idx = false
  freedClear : c.g.freed.getLsbD c.idx = false
  transit : ∀ s ∈ c.H.slots, s.owner = c.g.addr → s.idx ≠ c.idx
  stackLow : c.fileDepth ≤ c.call.rsp.toNat
  stackHigh : c.call.rsp.toNat + 8 ≤ Memory.userLimit
  stackRW : Readable m c.fileStack.1 c.fileStack.2 ∧ Writable c.E.code m c.fileStack.1 c.fileStack.2
  retOk : (memLoad m c.call.rsp 64).toNat < Memory.userLimit
  codeOk : c.E.code = image.code
  stackFields : ∀ f ∈ c.H.fields, NumDisjoint f.range c.fileStack
  stackCtx : NumDisjoint c.fileStack (ctxAddr, ctxSize)
  stackRegions : ∀ r ∈ c.H.regions, NumDisjoint r.range c.fileStack
  /-- The System V entry alignment: `rsp + 8` is 16-aligned (the release path spills XMM0 with
  `movaps`). -/
  rspAlign : c.call.rsp.toNat % 16 = 8

/-- **`nontrivial_free(g, idx)`** (RDI = `g`, ESI = `idx`). -/
def ntfSpec : FnSpec KernelData where
  Ctx := NtfCtx
  pre := NtfPre
  post c o := c.call.Returns o ∧ ∃ H' mi, NtfRel c.H c.g c.idx H' mi ∧ HeapMem c.E o.store H' ∧
    word o.values 0 = mi.1 ∧ word o.values 2 = mi.2 ∧
    KeptBytes c.call.mem o.store (c.fileStack :: c.H.footprint)

/-- What the entry gives every run: the invariant split, the stack arithmetic, and the push of
RBX. -/
structure Entry (c : NtfCtx) (args : Regs) (m : KernelData) : Prop where
  wf : HeapWF c.E c.H
  mem : HeapMem c.E m c.H
  rsp8 : (c.call.rsp - 8).toNat = c.call.rsp.toNat - 8
  stk : c.fileStack.1.toNat = c.call.rsp.toNat - c.fileDepth
  len : 64 ≤ c.fileDepth

theorem Entry.of {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m) :
    Entry c args m := by
  have hlen : 64 ≤ c.fileDepth := by unfold NtfCtx.fileDepth Free.ntfWriteDepth; split <;> omega
  have hlo := hp.stackLow
  exact ⟨hp.inv.1, hp.inv.2, rsp_sub_toNat (k := 8) (by omega),
    rsp_sub_toNat (a := c.call.rsp) (k := c.fileDepth) hlo, hlen⟩

/-- A range of the stack scratch, given by its offset below RSP. -/
theorem stack_within {c : NtfCtx} {args : Regs} {m : KernelData} (_hp : NtfPre c args m)
    (he : Entry c args m) {a : BitVec 64} {n : Nat} (h1 : c.call.rsp.toNat - c.fileDepth ≤ a.toNat)
    (h2 : a.toNat + n ≤ c.call.rsp.toNat + 8) : Within (a, n) c.fileStack := by
  have hs : (c.call.rsp - BitVec.ofNat 64 c.fileDepth).toNat = c.call.rsp.toNat - c.fileDepth :=
    he.stk
  simp only [Within, NtfCtx.fileStack, hs]; constructor <;> omega

theorem stack_apart_fields {c : NtfCtx} {args : Regs} {m : KernelData}
    (hp : NtfPre c args m) {w : Range} (hw : Within w c.fileStack) :
    ∀ f ∈ c.H.fields, NumDisjoint f.range w := fun f hf =>
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (hp.stackFields f hf)

/-- The push of RBX keeps the heap in memory. -/
theorem push_mem {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) (v : BitVec 64) :
    HeapMem c.E (memStore m (c.call.rsp - 8) v) c.H ∧
      KeptBytes m (memStore m (c.call.rsp - 8) v) [(c.call.rsp - 8, 64 / 8)] ∧
      AllInjective (memStore m (c.call.rsp - 8) v) := by
  have hk := KeptBytes.store m (c.call.rsp - 8) v
  have hw : Within (c.call.rsp - 8, 64 / 8) c.fileStack :=
    stack_within hp he (by rw [he.rsp8]; have := he.len; omega) (by rw [he.rsp8]; omega)
  refine ⟨he.mem.frame hp.inj hk fun w hw' => ?_, hk, hp.inj.of_space hk.space⟩
  rw [List.mem_singleton] at hw'; subst hw'
  refine ⟨by simp only; rw [he.rsp8]; have := hp.stackHigh; omega, stack_apart_fields hp hw⟩
/-- The stack bytes at `rsp - 8` (saved RBX) and `rsp` (return address) are apart from every
heap field. -/
theorem slots_within {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) :
    Within (c.call.rsp - 8, 8) c.fileStack ∧ Within (c.call.rsp, 8) c.fileStack := by
  constructor
  · exact stack_within hp he (by rw [he.rsp8]; have := he.len; omega) (by rw [he.rsp8]; omega)
  · exact stack_within hp he (by have := he.len; omega) (by omega)

/-- **The end of every run that keeps the group**: `a_or` (b11), then pop and return (b12). -/
theorem finish {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) {HB : HeapState} {mB : KernelData} (hlB : HeapLayout c.E HB)
    (hmemB : HeapMem c.E mB HB) {gB : Meta} (hgB : gB ∈ HB.metas) (hgBa : gB.addr = c.g.addr)
    (hinjB : AllInjective mB) (hkB : KeptBytes m mB (c.fileStack :: c.H.footprint))
    (hpush : memLoad mB (c.call.rsp - 8) 64 = word args 3)
    (hret : memLoad mB c.call.rsp 64 = c.call.ret)
    {v : Regs} (hk : NKeep args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24)
    (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx))
    (hfrB : memLoad mB (c.g.addr + 28) 32 = gB.freed) :
    ∃ o, ExecWithin image 8 (atBlock 12 Fn.nontrivial_free.b12 v mB) o ∧
      c.call.Returns o ∧ HeapMem c.E o.store (HB.updMetas (orMeta gB c.idx)) ∧
      word o.values 0 = 0 ∧ word o.values 2 = 0 ∧
      KeptBytes m o.store (c.fileStack :: c.H.footprint) := by
  obtain ⟨hargs, hm⟩ := hp.holds
  subst hargs hm
  obtain ⟨hw28, hl28⟩ := freed_ok hlB hmemB hgB
  rw [hgBa] at hw28 hl28
  obtain ⟨v', s11, k11, e4, h0', h2'⟩ := b12_step v mB h3 h6 (hp.codeOk ▸ hw28) hl28
  rw [hfrB] at s11
  obtain ⟨wpush, wret⟩ := slots_within hp he
  have hga : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  have hlowg := he.wf.layout.struct_low hga
  have e28 : (c.g.addr + 28).toNat = c.g.addr.toNat + 28 :=
    toNat_add_small (c := 28) (by unfold Memory.userLimit metaBytes at *; omega)
  -- the freed field of `g` in `H` is apart from the stack
  have hfrField : (⟨c.g.addr + 0x1c, 4, c.g.freed.setWidth 64⟩ : Field) ∈ c.H.fields :=
    HeapState.mem_fields_meta hp.hg (by simp [HeapState.metaFieldsOf])
  have hapS := hp.stackFields _ hfrField
  have hap_push : NumDisjoint (c.call.rsp - 8, 64 / 8) (c.g.addr + 28, 32 / 8) :=
    (NumDisjoint.within (show Within _ c.fileStack from wpush) ⟨Nat.le_refl _, Nat.le_refl _⟩
      hapS.symm)
  have hap_ret : NumDisjoint (c.call.rsp, 64 / 8) (c.g.addr + 28, 32 / 8) :=
    (NumDisjoint.within (show Within _ c.fileStack from wret) ⟨Nat.le_refl _, Nat.le_refl _⟩
      hapS.symm)
  have hsp := hkB.space
  have hlow28 : (c.g.addr + 28).toNat + 32 / 8 ≤ Memory.userLimit := by
    rw [e28]; unfold metaBytes at hlowg; omega
  have hpush8 : (c.call.rsp - 8).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [he.rsp8]; have := hp.stackHigh; omega
  have hret8 : c.call.rsp.toNat + 64 / 8 ≤ Memory.userLimit := by have := hp.stackHigh; omega
  have lpush : memLoad (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) (c.call.rsp - 8) 64 = word c.call.args 3 := by
    rw [load_store_apart hinjB rfl hpush8 hlow28 hap_push, hpush]
  have lret : memLoad (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) c.call.rsp 64 = c.call.ret := by
    rw [load_store_apart hinjB rfl hret8 hlow28 hap_ret, hret]
  have rS : Readable c.call.mem c.fileStack.1 c.fileStack.2 := hp.stackRW.1
  have rpush : Readable (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) (c.call.rsp - 8) 8 :=
    Readable.memStore (hkB.readable (rS.sub wpush.1 wpush.2)) _ _
  have rret : Readable (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) c.call.rsp 8 :=
    Readable.memStore (hkB.readable (rS.sub wret.1 wret.2)) _ _
  obtain ⟨ar1, ar2, ar3⟩ := rsp_arith c.call.rsp
  have h4' : Value.get 64 v'[4] = c.call.rsp - 24 := by rw [e4]; exact h4
  obtain ⟨o, s12, hst, htag, ho4, ho3, ho0, ho2, k12⟩ := b13_step v' (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx))
    (by rw [h4', ar1]; exact rpush) (by rw [h4', ar2]; exact rret)
    (by rw [h4', ar2, lret]; exact hp.retOk)
  refine ⟨o, (ExecWithin.step func_nontrivial_free (N := 3) (by decide) (by decide) s11
    (ExecWithin.doneAt func_nontrivial_free (n := 3) s12 (by decide))).mono (by omega), ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [htag, h4', ar2, lret]
  · show Value.get 64 o.values[4] = Value.get 64 c.call.args[4] + 8
    rw [ho4, h4', ar3]; rfl
  · obtain ⟨k5, k12', k13, k14, k15, k53⟩ := (hk.trans k11).trans k12
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Value.get 64 o.values[3] = Value.get 64 c.call.args[3]
      rw [ho3, h4', ar1, lpush]; rfl
    · exact k5
    · exact k12'
    · exact k13
    · exact k14
    · exact k15
    · exact k53
  · rw [hst, ← hgBa]; exact HeapMem.orMeta hlB hmemB hinjB hgB c.idx
  · show Value.get 64 o.values[0] = 0; rw [ho0]; exact h0'
  · show Value.get 64 o.values[2] = 0; rw [ho2]; exact h2'
  · rw [hst]
    refine hkB.absorb (KeptBytes.store mB _ _) fun w' hw' => ?_
    rw [List.mem_singleton] at hw'; subst hw'
    refine ⟨(c.g.addr, metaBytes), ?_, by simp only; omega, by simp only; rw [e28]; unfold metaBytes; omega,
      hlowg⟩
    unfold HeapState.footprint
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hga, rfl⟩)))

/-- The push of RBX and what it leaves: the pushed value and return address readable back,
every field of `g` at the widths `b0` loads. -/
theorem after_push {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) :
    let m1 := memStore m (c.call.rsp - 8) (word args 3)
    HeapMem c.E m1 c.H ∧ AllInjective m1 ∧ KeptBytes m m1 (c.fileStack :: c.H.footprint) ∧
      MetaFacts m1 c.g ∧ memLoad m1 (c.call.rsp - 8) 64 = word args 3 ∧
      memLoad m1 c.call.rsp 64 = memLoad m c.call.rsp 64 ∧
      Writable image.code m (c.call.rsp - 8) 8 := by
  intro m1
  obtain ⟨hmem1, hk1, hinj1⟩ := push_mem hp he (word args 3)
  obtain ⟨wpush, wret⟩ := slots_within hp he
  have hW : Writable c.E.code m (c.call.rsp - 8) 8 := hp.stackRW.2.sub wpush.1 wpush.2
  rw [hp.codeOk] at hW
  have hpush8 : (c.call.rsp - 8).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [he.rsp8]; have := hp.stackHigh; omega
  have hret8 : c.call.rsp.toNat + 64 / 8 ≤ Memory.userLimit := by have := hp.stackHigh; omega
  have hd : NumDisjoint (c.call.rsp, 64 / 8) (c.call.rsp - 8, 64 / 8) := by
    unfold NumDisjoint; simp only; rw [he.rsp8]; have := he.len; have := hp.stackLow; omega
  refine ⟨hmem1, hinj1, ?_, MetaFacts.of_fields fun f hf =>
    hmem1.fields f (HeapState.mem_fields_meta hp.hg hf), ?_, ?_, hW⟩
  · refine (KeptBytes.refl m _).absorb hk1 fun w hw => ?_
    rw [List.mem_singleton] at hw; subst hw
    exact ⟨c.fileStack, List.mem_cons_self, wpush.1, wpush.2, by
      have h1 := hp.stackHigh; have h2 := he.stk; have h3 := hp.stackLow
      simp only [NtfCtx.fileStack] at h2 ⊢; omega⟩
  · exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ hW
  · exact load_store_apart hp.inj rfl hret8 hpush8 hd

/-- `mask = 0` and `mask + self ≠ all` force a class below 48 (class 63 has one slot). -/
theorem sc_of_keep {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (hne : selfMask c.idx + (c.g.freed ||| c.g.avail) ≠ allMask32 c.g)
    (hz : c.g.freed ||| c.g.avail = 0) : c.g.sc < 48 := by
  obtain ⟨-, hsc, -, -, h63⟩ := hp.inv.1.metaOk c.g hp.hg
  rcases hsc with h | h
  · exact h
  · obtain ⟨hl, -⟩ := h63 h
    have hi : c.idx = 0 := by have := hp.idxLe; omega
    exfalso; apply hne
    rw [hz, hi]; unfold allMask32; rw [hl]; decide

set_option maxHeartbeats 400000 in
/-- **The runs that only set the slot's freed bit** (`NtfRel.orOnly`). -/
theorem or_run {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (hne : selfMask c.idx + (c.g.freed ||| c.g.avail) ≠ allMask32 c.g)
    (hcase : c.g.freed ||| c.g.avail ≠ 0 ∨
      (c.g.freed ||| c.g.avail = 0 ∧ c.H.active c.g.sc = c.g.addr)) :
    ∃ o, ExecWithin image 64 (atBlock 0 Fn.nontrivial_free.b0 args m) o ∧ ntfSpec.post c o := by
  have capacity := retainStride_of_nonlast (hp.inv.1.metaOk _ hp.hg).2.2.2.1
    hp.idxLe hp.availClear hp.freedClear hne
  obtain ⟨hargs, hm⟩ := hp.holds
  subst hargs hm
  have he := Entry.of hp
  obtain ⟨hmem1, hinj1, hk1, hF1, lpush, lret, hW⟩ := after_push hp he
  have hidx : c.idx < 32 := by
    have := hp.idxLe; have := (hp.inv.1.metaOk c.g hp.hg).1; omega
  obtain ⟨v0, v1, s0, s0b, k1, h3_1, h4_1, h0_1, h6_1, h7_1, -, -, -, -⟩ := b01_step c.call.args c.call.mem (g := c.g) hp.rdi hp.rsi
    hidx hW hF1.word.1 hF1.freed.1 hF1.avail.1 hF1.word8 hF1.word16 hF1.freed.2 hF1.avail.2
  rw [ite_eq_right hne] at s0b
  obtain ⟨v2, s1, k2, e0_2, e3_2, e4_2, e6_2, -⟩ := b2_step v1 _ h7_1
  have fin := fun {v : Regs} (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
      (h4 : Value.get 64 v[4] = c.call.rsp - 24)
      (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx)) =>
    finish hp he he.wf.layout hmem1 hp.hg rfl hinj1 hk1 lpush lret hk h3 h4 h6
      hF1.freed.2
  rcases hcase with hnz | ⟨hz, hact⟩
  · rw [ite_eq_left hnz] at s1
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := fin (k1.trans k2) (by rw [e3_2]; exact h3_1)
      (by rw [e4_2]; exact h4_1) (by rw [e6_2]; exact h6_1)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1 hex)).mono
      (by omega), hret, _, (0, 0), NtfRel.orOnly (Or.inl hnz) capacity, hmem, h0, h2, hk⟩
  · rw [ite_eq_right (not_not_intro hz)] at s1
    have hsc := sc_of_keep hp hne hz
    obtain ⟨v3, s2, k3, e0_3, e3_3, e4_3, e6_3, -⟩ := b3_step v2 _ (by rw [e0_2]; exact h0_1) hsc
    have hact_f : (HeapState.ctxField (0x50 + 8 * c.g.sc) 8 (c.H.active c.g.sc)) ∈ c.H.fields := by
      unfold HeapState.fields HeapState.ctxFields
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr
        ⟨c.g.sc, hsc, rfl⟩))))))))
    have hactF : Readable _ (activeAddr c.g.sc) 8 ∧
        memLoad _ (activeAddr c.g.sc) 64 = (c.H.active c.g.sc).setWidth 64 :=
      hmem1.fields _ hact_f
    obtain ⟨v4, s4, k4, e3_4, e4_4, e6_4, -, -, -⟩ := b5_step v3 _ (ga := c.g.addr) (by rw [e0_3, e0_2]; exact h0_1)
      (by rw [e3_3, e3_2]; exact h3_1) hsc hactF.1 (hactF.2.trans (BitVec.setWidth_eq _))
    rw [ite_eq_left hact] at s4
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := fin (((k1.trans k2).trans k3).trans k4)
      (by rw [e3_4, e3_3, e3_2]; exact h3_1) (by rw [e4_4, e4_3, e4_2]; exact h4_1)
      (by rw [e6_4, e6_3, e6_2]; exact h6_1)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1
        (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s2
          (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s4 hex)))).mono
      (by omega), hret, _, (0, 0), NtfRel.orOnly (Or.inr hact) capacity, hmem, h0, h2, hk⟩
/-- A stack range is apart from every meta struct and from the context. -/
theorem stack_struct {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    {w : Range} (hw : Within w c.fileStack) {a : BitVec 64}
    (ha : a ∈ c.H.metaAddrs ++ c.H.freeAddrs) : NumDisjoint (a, metaBytes) w := by
  obtain ⟨r, hr, -, hwr, -⟩ := hp.inv.1.layout.struct_within ha
  exact NumDisjoint.within hwr hw (hp.stackRegions r hr)

theorem stack_ctx {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    {w : Range} (hw : Within w c.fileStack) : NumDisjoint (ctxAddr, ctxSize) w :=
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw hp.stackCtx.symm

set_option maxHeartbeats 1000000 in
/-- **The runs that re-queue a full group** (`NtfRel.requeue`): off its ring, it goes to the
ring's tail (`b11`) or forms the ring alone (`b67`), then `a_or`. -/
theorem requeue_run {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (hne : selfMask c.idx + (c.g.freed ||| c.g.avail) ≠ allMask32 c.g)
    (hz : c.g.freed ||| c.g.avail = 0) (hact : c.H.active c.g.sc ≠ c.g.addr) :
    ∃ o, ExecWithin image 96 (atBlock 0 Fn.nontrivial_free.b0 args m) o ∧ ntfSpec.post c o := by
  have capacity := retainStride_of_nonlast (hp.inv.1.metaOk _ hp.hg).2.2.2.1
    hp.idxLe hp.availClear hp.freedClear hne
  obtain ⟨hargs, hm⟩ := hp.holds
  subst hargs hm
  have he := Entry.of hp
  have hwf := he.wf
  have hl := hwf.layout
  obtain ⟨hmem1, hinj1, hk1, hF1, lpush, lret, hW⟩ := after_push hp he
  have hidx : c.idx < 32 := by
    have := hp.idxLe; have := (hp.inv.1.metaOk c.g hp.hg).1; omega
  have hsc := sc_of_keep hp hne hz
  have hoff := off_ring hwf hp.hg hz hact
  obtain ⟨-, -, hprev0, hnext0⟩ := hwf.offRing c.g hp.hg hoff
  have hga : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  obtain ⟨wpush, wret⟩ := slots_within hp he
  -- b0 … b9
  obtain ⟨v0, v1, s0, s0b, k1, h3_1, h4_1, h0_1, h6_1, h7_1, -, h23_1, -, -⟩ := b01_step c.call.args c.call.mem
    (g := c.g) hp.rdi hp.rsi hidx hW hF1.word.1 hF1.freed.1 hF1.avail.1 hF1.word8 hF1.word16
    hF1.freed.2 hF1.avail.2
  rw [ite_eq_right hne] at s0b
  obtain ⟨v2, s1, k2, e0_2, e3_2, e4_2, e6_2, e23_2⟩ := b2_step v1 _ h7_1
  rw [ite_eq_right (not_not_intro hz)] at s1
  obtain ⟨v3, s2, k3, e0_3, e3_3, e4_3, e6_3, e23_3⟩ := b3_step v2 _ (by rw [e0_2]; exact h0_1) hsc
  have hact_f : (HeapState.ctxField (0x50 + 8 * c.g.sc) 8 (c.H.active c.g.sc)) ∈ c.H.fields := by
    unfold HeapState.fields HeapState.ctxFields
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr
      ⟨c.g.sc, hsc, rfl⟩))))))))
  have hactF : Readable _ (activeAddr c.g.sc) 8 ∧
      memLoad _ (activeAddr c.g.sc) 64 = (c.H.active c.g.sc).setWidth 64 :=
    hmem1.fields _ hact_f
  obtain ⟨v4, s4, k4, e3_4, e4_4, e6_4, e23_4, h8_4, h2_4⟩ := b5_step v3 _ (ga := c.g.addr)
    (by rw [e0_3, e0_2]; exact h0_1) (by rw [e3_3, e3_2]; exact h3_1) hsc hactF.1
    (hactF.2.trans (BitVec.setWidth_eq _))
  rw [ite_eq_right hact] at s4
  have h3_4 : Value.get 64 v4[3] = c.g.addr := by rw [e3_4, e3_3, e3_2]; exact h3_1
  obtain ⟨v5, s5, k5, e2_5, e3_5, e4_5, e6_5, e8_5, e23_5⟩ := b6_step v4 _ h3_4 hF1.next.1
    (hF1.next.2.trans hnext0)
  obtain ⟨v6, s7, k6, e2_6, e3_6, e4_6, e6_6, e8_6, e23_6⟩ := b8_step v5 _
    (by rw [e3_5]; exact h3_4) hF1.prev.1 (hF1.prev.2.trans hprev0)
  obtain ⟨v7, s9, k7, e3_7, e4_7, e6_7, e8_7, e23_7, h0_7, h2_7⟩ := b10_step v6 _
    (by rw [e8_6, e8_5]; exact h8_4) (by rw [e2_6, e2_5]; exact h2_4) hsc hactF.1
    (hactF.2.trans (BitVec.setWidth_eq _))
  have h3_7 : Value.get 64 v7[3] = c.g.addr := by rw [e3_7, e3_6, e3_5]; exact h3_4
  have h4_7 : Value.get 64 v7[4] = c.call.rsp - 24 := by
    rw [e4_7, e4_6, e4_5, e4_4, e4_3, e4_2]; exact h4_1
  have h6_7 : Value.get 64 v7[6] = BitVec.setWidth 64 (selfMask c.idx) := by
    rw [e6_7, e6_6, e6_5, e6_4, e6_3, e6_2]; exact h6_1
  have h23_7 : Value.get 128 v7[23] = pairOf c.g.addr := by
    rw [e23_7, e23_6, e23_5, e23_4, e23_3, e23_2]; exact h23_1
  have hk7 : NKeep c.call.args v7 :=
    (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7
  have hlowg := hl.struct_low hga
  obtain ⟨hrdg, hwrg⟩ := HeapInv.struct_writable hl hmem1 hga
  rw [hp.codeOk] at hwrg
  have hlB : HeapLayout c.E (queueState c.H c.g) :=
    (hl.setRing _ _).updMetas (queueMeta_shape _ _ _)
  by_cases hhd : c.H.active c.g.sc = 0
  · -- the ring is empty: `b67`
    rw [ite_eq_left hhd] at s9
    have hr : c.H.rings c.g.sc = [] := by
      cases hrs : c.H.rings c.g.sc with
      | nil => rfl
      | cons a l =>
        exfalso
        obtain ⟨-, x, hx, hxa, -⟩ := hwf.ringClass c.g.sc a (by rw [hrs]; exact List.mem_cons_self)
        have hne0 := hl.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hx))
        apply hne0; rw [hxa]
        have : c.H.active c.g.sc = a := by unfold HeapState.active; rw [hrs]; rfl
        rw [← this, hhd]
    have hw16 : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3))
        c.g.addr 16 := hwrg.sub (Nat.le_refl _) (by unfold metaBytes; omega)
    have hwA : Writable image.code (memStore (memStore c.call.mem (c.call.rsp - 8)
        (word c.call.args 3)) c.g.addr (Value.get 128 v7[23])) (activeAddr c.g.sc) 8 := by
      rw [← hp.codeOk]
      exact Writable.memStore (hmem1.ctxRW.2.sub (activeAddr_within hsc).1
        (activeAddr_within hsc).2) _ _
    obtain ⟨v8, s66, k8, e3_8, e4_8, e6_8⟩ := b67_step v7 _ h3_7 (by rw [e8_7, e8_6, e8_5]; exact h8_4)
      h2_7 hsc hw16 hwA
    rw [h23_7] at s66
    have hmemB := HeapMem.queueEmpty hl hmem1 hinj1 hp.hg hsc hr
    have hkst := (KeptBytes.store _ c.g.addr (pairOf c.g.addr)).trans
      (KeptBytes.store (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3))
        c.g.addr (pairOf c.g.addr)) (activeAddr c.g.sc) c.g.addr)
    have hinjB := hinj1.of_space hkst.space
    have hkB := kept_into (kept_into hk1 (x := c.g.addr) (pairOf c.g.addr) (struct_in_foot hga c.fileStack)
        (by simp only [Within]; unfold metaBytes; omega) hlowg)
      c.g.addr (ctx_in_foot c.H c.fileStack) (activeAddr_within hsc)
      (by rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega)
    have hlowA : (activeAddr c.g.sc).toNat + 8 ≤ Memory.userLimit := by
      rw [activeAddr_toNat hsc]; unfold Memory.userLimit; omega
    have apartW : ∀ {w : Range}, Within w c.fileStack → w.1.toNat + w.2 ≤ Memory.userLimit →
        ∀ w' ∈ [(c.g.addr, 128 / 8)] ++ [(activeAddr c.g.sc, 64 / 8)],
          w'.1.toNat + w'.2 ≤ Memory.userLimit ∧ NumDisjoint w w' := by
      intro w hw hwl w' hw'
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨by simp only; unfold metaBytes at hlowg; omega, (NumDisjoint.within
          (show Within (c.g.addr, 128 / 8) (c.g.addr, metaBytes) by
            simp only [Within]; unfold metaBytes; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩
          (stack_struct hp hw hga)).symm⟩
      · exact ⟨hlowA, (NumDisjoint.within (activeAddr_within hsc) ⟨Nat.le_refl _, Nat.le_refl _⟩
          (stack_ctx hp hw)).symm⟩
    have hpushB : memLoad (memStore (memStore (memStore c.call.mem (c.call.rsp - 8)
        (word c.call.args 3)) c.g.addr (pairOf c.g.addr)) (activeAddr c.g.sc) c.g.addr)
        (c.call.rsp - 8) 64 = word c.call.args 3 := by
      rw [hkst.load_disj hinj1 (by rw [he.rsp8]; have := hp.stackHigh; omega)
        (fun w hw => apartW wpush (by simp only; rw [he.rsp8]; have := hp.stackHigh; omega) w hw)]
      exact lpush
    have hretB : memLoad (memStore (memStore (memStore c.call.mem (c.call.rsp - 8)
        (word c.call.args 3)) c.g.addr (pairOf c.g.addr)) (activeAddr c.g.sc) c.g.addr)
        c.call.rsp 64 = c.call.ret := by
      rw [hkst.load_disj hinj1 (by have := hp.stackHigh; omega)
        (fun w hw => apartW wret (by simp only; have := hp.stackHigh; omega) w hw)]
      exact lret
    have hgB : queueMeta c.g ((c.H.rings c.g.sc).headD c.g.addr)
        ((c.H.rings c.g.sc).getLastD c.g.addr) c.g ∈ (queueState c.H c.g).metas :=
      mem_updMetas hp.hg
    have hgBF := MetaFacts.of_fields fun f hf => hmemB.fields f (HeapState.mem_fields_meta hgB hf)
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := finish hp he hlB hmemB hgB
      (queueMeta_shape _ _ _ _).addr hinjB hkB hpushB hretB (hk7.trans k8)
      (by rw [e3_8]; exact h3_7) (by rw [e4_8]; exact h4_7) (by rw [e6_8]; exact h6_7)
      (by have := hgBF.freed.2; rwa [(queueMeta_shape _ _ _ c.g).addr] at this)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1
        (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s2
          (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s4
            (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s5
              (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s7
                (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s9
                  (ExecWithin.step func_nontrivial_free (N := 3) (by decide) (by decide) s66
                    hex)))))))).mono (by omega), hret, _, (0, 0),
      NtfRel.requeue hz hact hsc capacity, ?_, h0, h2, hk⟩
    rw [orMeta_congr (queueMeta_shape _ _ _ c.g).addr] at hmem
    exact hmem
  · -- the ring is not empty: `b11` puts `g` between its tail and head
    rw [ite_eq_right hhd] at s9
    have hne : c.H.rings c.g.sc ≠ [] := by
      intro hrs; apply hhd; unfold HeapState.active; rw [hrs]; rfl
    obtain ⟨hdm, hhm, tlm, htm, hdma, htla, hprev, hdin, htin⟩ := ring_ends hwf hne
    have hhdA : c.H.active c.g.sc = hdm.addr := by rw [hdma]; rfl
    have hgh : c.g.addr ≠ hdm.addr := fun h => hoff (h ▸ mem_ringed hsc hdin)
    have hgt : c.g.addr ≠ tlm.addr := fun h => hoff (h ▸ mem_ringed hsc htin)
    have hha : hdm.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem hhm)
    have hta : tlm.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem htm)
    have hlowh := hl.struct_low hha
    have hlowt := hl.struct_low hta
    obtain ⟨hrdh, hwrh⟩ := HeapInv.struct_writable hl hmem1 hha
    obtain ⟨hrdt, hwrt⟩ := HeapInv.struct_writable hl hmem1 hta
    rw [hp.codeOk] at hwrh hwrt
    have hDgh := hl.structs_disjoint hga hha hgh
    have hDgt := hl.structs_disjoint hga hta hgt
    have hdF := MetaFacts.of_fields fun f hf => hmem1.fields f (HeapState.mem_fields_meta hhm hf)
    have eg8 : (c.g.addr + 8).toNat = c.g.addr.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold metaBytes at hlowg; unfold Memory.userLimit at hlowg; omega)
    have et8 : (tlm.addr + 8).toNat = tlm.addr.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold metaBytes at hlowt; unfold Memory.userLimit at hlowt; omega)
    unfold metaBytes at hlowg hlowh hlowt
    have hkM1 := KeptBytes.store (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr
    have hkM2 := hkM1.trans (KeptBytes.store _ c.g.addr tlm.addr)
    have hkM3 := hkM2.trans (KeptBytes.store _ (tlm.addr + 8) c.g.addr)
    have hkM4 := hkM3.trans (KeptBytes.store _ hdm.addr c.g.addr)
    have hw1 : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) 8 :=
      hwrg.sub (by rw [eg8]; omega) (by rw [eg8]; unfold metaBytes; omega)
    have hgw : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) c.g.addr 8 :=
      hwrg.sub (Nat.le_refl _) (by unfold metaBytes; omega)
    have htw : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (tlm.addr + 8) 8 :=
      hwrt.sub (by rw [et8]; omega) (by rw [et8]; unfold metaBytes; omega)
    have hhw : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) hdm.addr 8 :=
      hwrh.sub (Nat.le_refl _) (by unfold metaBytes; omega)
    have htl : memLoad (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) hdm.addr 64 = tlm.addr := by
      rw [load_store_apart hinj1 rfl (by omega) (by rw [eg8]; omega)
        (by unfold NumDisjoint at hDgh ⊢; simp only at hDgh ⊢; rw [eg8]; unfold metaBytes at hDgh
            omega)]
      exact hdF.prev.2.trans hprev
    have hhd' : memLoad (memStore (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) c.g.addr tlm.addr) (tlm.addr + 8) c.g.addr) (c.g.addr + 8) 64 = hdm.addr := by
      rw [load_store_apart hinj1 hkM2.space (by rw [eg8]; omega)
          (by rw [et8]; omega)
          (by unfold NumDisjoint at hDgt ⊢; simp only at hDgt ⊢; rw [eg8, et8]
              unfold metaBytes at hDgt; omega),
        load_store_apart hinj1 hkM1.space (by rw [eg8]; omega) (by omega)
          (by unfold NumDisjoint; simp only; rw [eg8]; omega),
        memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ hw1]
    obtain ⟨v8, s10, k8, e3_8, e4_8, e6_8⟩ := b11_step v7 (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (ga := c.g.addr) (hd := hdm.addr)
      (tl := tlm.addr) h3_7 (h0_7.trans hhdA) hw1 (hdF.prev.1.memStore _ _) htl
      (hgw.memStore _ _) ((htw.memStore _ _).memStore _ _)
      (((hrdg.sub (by rw [eg8]; omega) (by rw [eg8]; unfold metaBytes; omega)).memStore _ _).memStore
        _ _ |>.memStore _ _) hhd' (((hhw.memStore _ _).memStore _ _).memStore _ _)
    have hr : (c.H.rings c.g.sc).headD c.g.addr = hdm.addr := by
      rw [hdma]; cases h : c.H.rings c.g.sc with
      | nil => exact absurd h hne
      | cons a l => rfl
    have hrt : (c.H.rings c.g.sc).getLastD c.g.addr = tlm.addr := by
      rw [htla]; cases h : c.H.rings c.g.sc with
      | nil => exact absurd h hne
      | cons a l => rfl
    have hmemB := HeapMem.queueCons hl hmem1 hinj1 hp.hg hhm htm hgh hgt hne hr hrt
    have hinjB := hinj1.of_space hkM4.space
    have hkB := kept_into (kept_into (kept_into (kept_into hk1 (x := c.g.addr + 8) hdm.addr
        (struct_in_foot hga c.fileStack) (by simp only [Within]; rw [eg8]; unfold metaBytes; omega)
        (by unfold metaBytes; omega))
      (x := c.g.addr) tlm.addr (struct_in_foot hga c.fileStack)
        (by simp only [Within]; unfold metaBytes; omega) (by unfold metaBytes; omega))
      (x := tlm.addr + 8) c.g.addr (struct_in_foot hta c.fileStack)
        (by simp only [Within]; rw [et8]; unfold metaBytes; omega) (by unfold metaBytes; omega))
      (x := hdm.addr) c.g.addr (struct_in_foot hha c.fileStack)
        (by simp only [Within]; unfold metaBytes; omega) (by unfold metaBytes; omega)
    have apartW : ∀ {w : Range}, Within w c.fileStack →
        ∀ w' ∈ [(c.g.addr + 8, 64 / 8)] ++ [(c.g.addr, 64 / 8)] ++ [(tlm.addr + 8, 64 / 8)] ++
          [(hdm.addr, 64 / 8)], w'.1.toNat + w'.2 ≤ Memory.userLimit ∧ NumDisjoint w w' := by
      intro w hw w' hw'
      simp only [List.mem_append, List.mem_singleton] at hw'
      have sg := stack_struct hp hw hga
      have st := stack_struct hp hw hta
      have sh := stack_struct hp hw hha
      unfold NumDisjoint at sg st sh
      unfold metaBytes at sg st sh
      rcases hw' with ((rfl | rfl) | rfl) | rfl
      · refine ⟨by simp only; rw [eg8]; omega, ?_⟩; unfold NumDisjoint; simp only at sg ⊢; rw [eg8]
        omega
      · refine ⟨by simp only; omega, ?_⟩; unfold NumDisjoint; simp only at sg ⊢; omega
      · refine ⟨by simp only; rw [et8]; omega, ?_⟩; unfold NumDisjoint; simp only at st ⊢; rw [et8]
        omega
      · refine ⟨by simp only; omega, ?_⟩; unfold NumDisjoint; simp only at sh ⊢; omega
    have hpushB : memLoad (memStore (memStore (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) c.g.addr tlm.addr) (tlm.addr + 8) c.g.addr) hdm.addr c.g.addr) (c.call.rsp - 8) 64 = word c.call.args 3 := by
      rw [hkM4.load_disj hinj1 (by rw [he.rsp8]; have := hp.stackHigh; omega)
        (fun w hw => apartW wpush w hw)]
      exact lpush
    have hretB : memLoad (memStore (memStore (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) c.g.addr tlm.addr) (tlm.addr + 8) c.g.addr) hdm.addr c.g.addr) c.call.rsp 64 = c.call.ret := by
      rw [hkM4.load_disj hinj1 (by have := hp.stackHigh; omega) (fun w hw => apartW wret w hw)]
      exact lret
    have hgB : queueMeta c.g ((c.H.rings c.g.sc).headD c.g.addr)
        ((c.H.rings c.g.sc).getLastD c.g.addr) c.g ∈ (queueState c.H c.g).metas :=
      mem_updMetas hp.hg
    have hgBF := MetaFacts.of_fields fun f hf => hmemB.fields f (HeapState.mem_fields_meta hgB hf)
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := finish hp he hlB hmemB hgB
      (queueMeta_shape _ _ _ _).addr hinjB hkB hpushB hretB (hk7.trans k8)
      (by rw [e3_8]; exact h3_7) (by rw [e4_8]; exact h4_7) (by rw [e6_8]; exact h6_7)
      (by have := hgBF.freed.2; rwa [(queueMeta_shape _ _ _ c.g).addr] at this)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1
        (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s2
          (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s4
            (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s5
              (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s7
                (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s9
                  (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s10
                    hex)))))))).mono (by omega), hret, _, (0, 0),
      NtfRel.requeue hz hact hsc capacity, ?_, h0, h2, hk⟩
    rw [orMeta_congr (queueMeta_shape _ _ _ c.g).addr] at hmem
    exact hmem

end ProvableZdr.Mallocng.Ntf.FileFrame
