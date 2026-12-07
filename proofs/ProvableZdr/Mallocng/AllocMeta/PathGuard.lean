import ProvableZdr.Mallocng.AllocMeta.MmapCall

/-!
# `alloc_meta`'s guard page (path v, blocks 39 and 40)

After block 37's growth of two pages at the break `b`, block 39 maps `[b, b + 4096)` `PROT_NONE`
(`MAP_FIXED`) and ignores the result; block 40 stores the new break `b + 8192` and takes the area
at `b + 4096`. The guard page ends mapped (a region `⟨b, 4096, .brk, .guard⟩`, one data page: it
may still be writable) or unmapped (no region, one `spent` page); `guard_tail_of` reaches `AtTail`
either way.
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.Basic.Space (Outside Allocated FilesApart RegionsOk)

/-- A heap frame depends only on the regions of the heap after. -/
theorem _root_.ProvableZdr.Mallocng.HeapFrameW.congr {H H₁ H₂ : HeapState} {W : List ProvableZdr.Llama2c.Range} {m m' : KernelData}
    (h : HeapFrameW H W m m' H₁) (hr : H₂.regions = H₁.regions) : HeapFrameW H W m m' H₂ := by
  have e : ∀ x, OffHeap H H₂ x ↔ OffHeap H H₁ x := by intro x; unfold OffHeap; rw [hr]
  exact ⟨fun x hx => h.mappings x ((e x).1 hx), fun x lx hx out => h.bytes x lx ((e x.toNat).1 hx) out,
    h.files, h.kernel⟩

/-- `HeapData` from the pages and the break. -/
theorem HeapPages.toData {E : HeapEnv} {m : KernelData} {H H' : HeapState} (hp : HeapPages E m H)
    (hr : H'.regions = H.regions) (hb : H'.dataBase = H.dataBase) (hs : H'.spent = H.spent)
    (brk : ∀ sp, m.currentSpace? = some sp → 0x419000 ≤ sp.programBreak.start ∧
      sp.programBreak.start ≤ sp.programBreak.current ∧ sp.programBreak.current < 2 ^ 63 ∧
      sp.programBreak.current % 4096 = 0 ∧
      (H'.ctx.brk ≠ 0 → H'.ctx.brk ≠ BitVec.allOnes 64 → sp.programBreak.current = H'.ctx.brk.toNat)) :
    HeapData E m H' := by
  have b := hp.budget
  unfold HeapState.dataPages at b
  refine ⟨?_, fun r hr' => hp.noFile r (hr ▸ hr'), fun r hr' => hp.regionsAnon r (hr ▸ hr'),
    hp.foreignMapped, brk⟩
  unfold HeapState.dataPages; rw [hr, hb, hs]; exact b

set_option maxHeartbeats 8000000 in
/-- **From block 40 after the guard `__mmap` to block 31**, the guard page's outcome given by its
regions `G` (none, with one more `spent` page, or the guard) and the call's memory with changes in
the new regions. -/
theorem guard_tail_of {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zz zo : KernelData} (h : AtNew c Hm v z) (r12 : word v 12 = 0)
    (ne0 : Hm.ctx.brk ≠ 0) (ne1 : Hm.ctx.brk ≠ BitVec.allOnes 64)
    (aft : AfterGrow z zz (Hm.ctx.brk.toNat / 4096) 2 (Hm.ctx.brk + 8192))
    (hle : Hm.ctx.brk.toNat + 8192 ≤ LinuxUser.Syscalls.Memory.Range.taskSize)
    (cmG : CallMem zz zo (fun x => ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x) (mmapWrites c))
    (spaceG : ∃ sp, zo.currentSpace? = some sp ∧ RegionsOk sp ∧
      sp.programBreak = (Memory.space zz).programBreak ∧ spaceDataPages sp ≤ spaceDataPages (Memory.space zz))
    (injo : AllInjective zo) (syso : HeapSys zo)
    {G : List Region} {extra : Nat}
    (hG : (G = [] ∧ extra = 1) ∨ (G = [⟨Hm.ctx.brk, 4096, .brk, .guard⟩] ∧ extra = 0))
    (cmN : CallMem z zo (fun x => ∃ r ∈ G ++ [⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩], InRange r.range x)
      (mmapWrites c))
    (mappedG : ∀ r ∈ G, ∀ x, InRange r.range x → ∃ mp, (Memory.space zo).mappingAt? x = some mp ∧
      (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous)
    (locG : ∀ r ∈ G, ∀ x, InRange r.range x → ∀ q off,
      Memory.location (Memory.space zo) x = some (q, off) → z.backing.nextPage ≤ q)
    {v' w : Regs}
    (kv : ∀ i (hi : i < Reg.count), (i = 3 ∨ i = 4 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) →
      v'[i] = v[i])
    (e5 : word v' 5 = Hm.ctx.brk + 8192) (ck : CalleeSavedKept v' w) (w4 : word w 4 = c.call.rsp - 40) :
    ∃ n v₂, n ≤ 30 ∧ StepsN image n (blk 40 Fn.__malloc_alloc_meta.b40 w zo [])
        (blk 31 Fn.__malloc_alloc_meta.b31 v₂
          (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192)) []) ∧
      AtTail c { Hm with spent := Hm.spent + extra } (Hm.ctx.brk + 4096)
        (Hm.regions ++ (G ++ [⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩])) 0 (Hm.ctx.brk + 8192) v₂
        (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192)) := by
  have code := pre.code
  have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  obtain ⟨spz, cspz, okz⟩ := h.sys.space
  have msz : Memory.space z = spz := by simp only [Memory.space, cspz, Option.getD_some]
  have hz := h.data.brk spz cspz
  have hcur : spz.programBreak.current = Hm.ctx.brk.toNat := hz.2.2.2.2 ne0 ne1
  have hbk : Hm.ctx.brk.toNat % 4096 = 0 := by rw [← hcur]; exact hz.2.2.2.1
  have hs : 0x419000 ≤ Hm.ctx.brk.toNat := by have := hz.1; have := hz.2.1; omega
  have e4 : (Hm.ctx.brk + 4096).toNat = Hm.ctx.brk.toNat + 4096 := by
    rw [BitVec.toNat_add]; change (Hm.ctx.brk.toNat + 4096) % 2 ^ 64 = _; omega
  have e8 : (Hm.ctx.brk + 8192).toNat = Hm.ctx.brk.toNat + 8192 := by
    rw [BitVec.toNat_add]; change (Hm.ctx.brk.toNat + 8192) % 2 ^ 64 = _; omega
  have in1 : ∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x ↔
      Hm.ctx.brk.toNat ≤ x ∧ x < Hm.ctx.brk.toNat + 4096 := by
    intro x; unfold Outside BackingStore.pageSize; omega
  have in2 : ∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 2 x ↔
      Hm.ctx.brk.toNat ≤ x ∧ x < Hm.ctx.brk.toNat + 8192 := by
    intro x; unfold Outside BackingStore.pageSize; omega
  have un : ∀ j < 8192, (Memory.space z).mappingAt? (Hm.ctx.brk.toNat + j) = none :=
    fun j hj => aft.was _ ((in2 _).2 ⟨by omega, by omega⟩)
  have un4 : ∀ j < 4096, (Memory.space z).mappingAt? ((Hm.ctx.brk + 4096).toNat + j) = none :=
    fun j hj => by rw [e4, Nat.add_assoc]; exact un _ (by omega)
  -- the new regions
  have areaZo : ∀ x, Hm.ctx.brk.toNat + 4096 ≤ x → x < Hm.ctx.brk.toNat + 8192 →
      (Memory.space zo).mappingAt? x = (Memory.space zz).mappingAt? x :=
    fun x h1 h2 => cmG.maps x (by rw [in1]; omega)
  have N_in : ∀ r ∈ G ++ [⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩],
      Hm.ctx.brk.toNat ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ Hm.ctx.brk.toNat + 8192 := by
    intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · cases hr'
      · rw [List.mem_singleton] at hr'; subst hr'; dsimp only; omega
    · rw [List.mem_singleton] at hr'; subst hr'; dsimp only; rw [e4]; omega
  have mappedN : ∀ r ∈ G ++ [⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩], ∀ x, InRange r.range x →
      ∃ mp, (Memory.space zo).mappingAt? x = some mp ∧ (∃ q, mp.backing = some q) ∧
        mp.kind = .privateAnonymous := by
    intro r hr x hin
    rcases List.mem_append.1 hr with hr' | hr'
    · exact mappedG r hr' x hin
    · rw [List.mem_singleton] at hr'; subst hr'
      unfold InRange at hin; dsimp only [Region.range] at hin; rw [e4] at hin
      obtain ⟨mp, hmp, hbk', hk, -⟩ := aft.page x ((in2 x).2 ⟨by omega, by omega⟩)
      exact ⟨mp, by rw [areaZo x (by omega) (by omega)]; exact hmp, hbk', hk⟩
  have locN : ∀ r ∈ G ++ [⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩], ∀ x, InRange r.range x →
      ∀ q off, Memory.location (Memory.space zo) x = some (q, off) → z.backing.nextPage ≤ q := by
    intro r hr x hin q off hl
    rcases List.mem_append.1 hr with hr' | hr'
    · exact locG r hr' x hin q off hl
    · rw [List.mem_singleton] at hr'; subst hr'
      unfold InRange at hin; dsimp only [Region.range] at hin; rw [e4] at hin
      rw [show Memory.location (Memory.space zo) x = Memory.location (Memory.space zz) x by
        simp only [Memory.location, AddressSpace.resolve, areaZo x (by omega) (by omega)]] at hl
      exact aft.newLoc x ((in2 x).2 ⟨by omega, by omega⟩) q off hl
  have pageRW : Readable zz (Hm.ctx.brk + 4096) 4096 ∧ Writable c.E.code zz (Hm.ctx.brk + 4096) 4096 := by
    refine rw_of_page (by rw [e4]; unfold Memory.userLimit; omega) aft.inj (fun i hi => ?_) fun x hx => ?_
    · exact aft.page _ (by rw [in2, e4]; omega)
    · have := code_bounds x (code ▸ hx)
      exact ⟨by unfold Memory.userLimit; omega, by simp only [NumDisjoint]; rw [e4]; omega⟩
  have offCodeG : ∀ x ∈ c.E.code, ¬ (fun x => ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x) x.1.toNat := by
    intro x hx hn; have := code_bounds x (code ▸ hx); rw [in1] at hn; omega
  have areaRWo : Readable zo (Hm.ctx.brk + 4096) 4096 ∧ Writable c.E.code zo (Hm.ctx.brk + 4096) 4096 :=
    ⟨cm_readable cmG pageRW.1 (fun i hi hn => by rw [in1, e4] at hn; omega),
      writable_through cmG pageRW.2 (fun i hi hn => by rw [in1, e4] at hn; omega) offCodeG⟩
  have rwN : ∀ r ∈ G ++ [⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩], r.kind.isRW = true →
      Readable zo r.base r.len ∧ Writable c.E.code zo r.base r.len := by
    intro r hr hrw
    rcases List.mem_append.1 hr with hr' | hr'
    · rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · cases hr'
      · rw [List.mem_singleton] at hr'; subst hr'; cases hrw
    · rw [List.mem_singleton] at hr'; subst hr'; exact areaRWo
  -- the budget
  obtain ⟨spo, cspo, okspo, pbo, wpo⟩ := spaceG
  obtain ⟨spg, cspg, okg, pbg, wpg⟩ := aft.space
  have mso : Memory.space zo = spo := by simp only [Memory.space, cspo, Option.getD_some]
  have msg : Memory.space zz = spg := by simp only [Memory.space, cspg, Option.getD_some]
  have wpN : spaceDataPages (Memory.space zo) ≤ spaceDataPages (Memory.space z) +
      ((G ++ [(⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩ : Region)]).map Region.dataPages).sum + extra := by
    rw [mso]; rw [msg] at wpo
    rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Region.dataPages] <;> omega
  obtain ⟨hm, hp, he, hf, bytes, placed⟩ := new_heap pre h (fun x hx => by have := code_bounds x (code ▸ hx); omega)
    N_in cmN (fun x h1 h2 => aft.was x ((in2 x).2 ⟨h1, h2⟩))
    mappedN locN rwN wpN
  -- block 40
  have w5 : word w 5 = Hm.ctx.brk + 8192 := ck.2.1.trans e5
  have w920 : Writable c.E.code zo (ctxAddr + BitVec.ofNat 64 920) 8 :=
    (ctx_rw hm (off := 920) (n := 8) (by unfold ctxSize; omega)).2
  obtain ⟨v₂, st40, e5₂, k₂⟩ := b40_step w zo [] (by rw [← code]; exact w920)
  rw [w5] at st40
  have p40 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st40
  have kb : KeptBytes zo (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192))
      [(ctxAddr + BitVec.ofNat 64 920, 8)] := KeptBytes.store zo _ _
  obtain ⟨bb, hbb⟩ := kb.eq
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have hs24 : 24 ≤ c.call.rsp.toNat := by omega
  have sa := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  have ta := (pre.scratchApart (c.tp, 8) (by simp)).1
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 := ProvableZdr.Llama2c.rsp_sub_toNat hs24
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have e920 := ctxWord_toNat (off := 920) (by unfold CtxWord ctxSize; omega)
  obtain ⟨t1, ee, e1, tap, eap⟩ := tls_nums pre
  simp only [NumDisjoint, ctxAddr_toNat, ctxSize, tb, amDepth] at sa ta
  -- the frame
  have unchN : ∀ x, (Memory.space z).mappingAt? x ≠ none →
      ¬ ∃ r ∈ G ++ [(⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩ : Region)], InRange r.range x := by
    rintro x hx ⟨r, hr, hin⟩
    obtain ⟨l, u⟩ := N_in r hr
    unfold InRange at hin; dsimp only [Region.range] at hin
    exact hx (aft.was x ((in2 x).2 ⟨by omega, by omega⟩))
  have offR : ∀ {a : BitVec 64} {n : Nat}, Readable z a n → ∀ i < n,
      ¬ ∃ r ∈ G ++ [(⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩ : Region)], InRange r.range (a.toNat + i) :=
    fun hr i hi => unchN _ (mapped_of_readable hr i hi)
  have rlow := h.frame.ret.1.1
  have stkOut : ∀ x, c.call.rsp.toNat - 24 ≤ x → x < c.call.rsp.toNat + 8 → OutsideAll (mmapWrites c) x := by
    intro x h1 h2 u hu hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> dsimp only at hin <;> (try rw [t48] at hin) <;>
      (try rw [t112] at hin) <;> omega
  have gv (i : Nat) (hi : i < Reg.count) (n5 : i ≠ 5) : v₂[i] = w[i] := k₂ i hi n5
  have ctlw : ProvableZdr.Llama2c.savedControls w = ProvableZdr.Llama2c.savedControls c.call.args := by
    refine ck.2.2.2.2.2.2.trans (Eq.trans ?_ h.frame.ctl)
    exact ProvableZdr.Llama2c.savedControls_of_eq (congrArg (Value.get 64) (kv 53 (by decide) (by decide)))
      (by rw [kv 39 (by decide) (by decide)])
  have fzo : AmFrame c.call v₂ zo := by
    refine ⟨?_, ?_, ?_, ?_, ?_,
      ⟨cm_readable cmN h.frame.rbx.1 (offR h.frame.rbx.1), ?_⟩,
      ⟨cm_readable cmN h.frame.rbp.1 (offR h.frame.rbp.1), ?_⟩,
      ⟨cm_readable cmN h.frame.r12.1 (offR h.frame.r12.1), ?_⟩,
      ⟨cm_readable cmN h.frame.ret.1 (offR h.frame.ret.1), ?_⟩, h.frame.low⟩
    · rw [show word v₂ 4 = word w 4 from congrArg (Value.get 64) (gv 4 (by decide) (by decide)), w4]
    · rw [show word v₂ 13 = word w 13 from congrArg (Value.get 64) (gv 13 (by decide) (by decide)),
        ck.2.2.2.1, show word v' 13 = word v 13 from congrArg (Value.get 64) (kv 13 (by decide) (by decide)),
        h.frame.r13]
    · rw [show word v₂ 14 = word w 14 from congrArg (Value.get 64) (gv 14 (by decide) (by decide)),
        ck.2.2.2.2.1, show word v' 14 = word v 14 from congrArg (Value.get 64) (kv 14 (by decide) (by decide)),
        h.frame.r14]
    · rw [show word v₂ 15 = word w 15 from congrArg (Value.get 64) (gv 15 (by decide) (by decide)),
        ck.2.2.2.2.2.1, show word v' 15 = word v 15 from congrArg (Value.get 64) (kv 15 (by decide) (by decide)),
        h.frame.r15]
    · refine Eq.trans ?_ ctlw
      exact ProvableZdr.Llama2c.savedControls_of_eq (congrArg (Value.get 64) (gv 53 (by decide) (by decide)))
        (by rw [gv 39 (by decide) (by decide)])
    · rw [cm_load cmN h.frame.rbx.1.1 (offR h.frame.rbx.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 24).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 24).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.rbx.2
    · have t16 : (c.call.rsp - BitVec.ofNat 64 16).toNat = c.call.rsp.toNat - 16 :=
        ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
      rw [cm_load cmN h.frame.rbp.1.1 (offR h.frame.rbp.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 16).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 16).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.rbp.2
    · have t8 : (c.call.rsp - BitVec.ofNat 64 8).toNat = c.call.rsp.toNat - 8 :=
        ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
      rw [cm_load cmN h.frame.r12.1.1 (offR h.frame.r12.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 8).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 8).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.r12.2
    · rw [cm_load cmN h.frame.ret.1.1 (offR h.frame.ret.1) (fun i hi => stkOut _ (by omega) (by
        have : i < 8 := hi; omega))]
      exact h.frame.ret.2
  have fr₅ := fzo.kept kb injo hs24 fun w hw => by
    rw [List.mem_singleton] at hw; subst hw
    refine ⟨by simp only [e920]; unfold Memory.userLimit; omega, ?_⟩
    simp only [NumDisjoint, e920, t24]; omega
  -- the heap at block 31
  have hm0 : HeapMem c.E zo Hm :=
    ⟨hm.fields, fun r hr hrw => hm.rw r (List.mem_append_left _ hr) hrw, hm.ctxRW⟩
  have hm2 := HeapMem.setBrk h.wf.layout hm0 injo (Hm.ctx.brk + 8192)
  have areaRW₅ : Readable (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192))
      (Hm.ctx.brk + 4096) 4096 ∧ Writable c.E.code (memStore zo (ctxAddr + BitVec.ofNat 64 920)
        (Hm.ctx.brk + 8192)) (Hm.ctx.brk + 4096) 4096 :=
    ⟨areaRWo.1.memStore _ _, areaRWo.2.memStore _ _⟩
  obtain ⟨regA, fldA, -, -, ctA, winA, tpA⟩ := h.pageApart pre un4
  have nPos : ∀ r ∈ G ++ [(⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩ : Region)], 0 < r.len := by
    intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · cases hr'
      · rw [List.mem_singleton] at hr'; subst hr'; show 0 < 4096; decide
    · rw [List.mem_singleton] at hr'; subst hr'; show 0 < 4096; decide
  have nDisj : (G ++ [(⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩ : Region)]).Pairwise
      fun r r' => NumDisjoint r.range r'.range := by
    rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact List.pairwise_singleton _ _
    · refine List.pairwise_pair.2 ?_
      simp only [NumDisjoint, Region.range]; rw [e4]; omega
  have wf' := newRegs_wf pre h (b := Hm.ctx.brk) (n := 8192) (by decide) hs hle
    un N_in nPos nDisj (p := Hm.ctx.brk + 4096) (by rw [e4]; omega)
    (List.mem_append_right _ (List.mem_singleton_self _)) (brk' := Hm.ctx.brk + 8192) (by rw [e8]; omega)
  have csz₅ : (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192)).currentSpace? = some spo := by
    rw [hbb]; exact cspo
  refine ⟨_, v₂, ?bound, p40, ⟨fr₅, ?r5, ?r12, ?mem, injo.of_space kb.space, { h.wf.layout with }, { wf' with },
    ?data, HeapSys.of_kept syso kb, ?errno, ?sofar, areaRW₅,
    ⟨.brk, List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))⟩, ctA, fldA, winA, tpA,
    ?tn, h.init, h.metas, h.slots, h.rings, h.frees, h.base, ?gout, ?gin, ?pages, h.areas, bytes.trans (breakBytes pre.inv.1 injo kb), placed,
    RegionCoverage.of_members (fun r hr => List.mem_append_left _ (h.cover r hr))⟩⟩
  case bound =>
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 40).length - 0) ≤ 30
    decide
  case r5 =>
    rw [e5₂, w5]; bv_omega
  case r12 =>
    rw [show word v₂ 12 = word w 12 from congrArg (Value.get 64) (gv 12 (by decide) (by decide)),
      ck.2.2.1, show word v' 12 = word v 12 from congrArg (Value.get 64) (kv 12 (by decide) (by decide)), r12]
    rfl
  case mem =>
    refine ⟨fun f hf => hm2.fields f hf, fun r hr hrw => ?_, hm2.ctxRW⟩
    rcases List.mem_append.1 hr with hr' | hr'
    · exact hm2.rw r hr' hrw
    · rcases List.mem_append.1 hr' with hg | ha
      · rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · cases hg
        · rw [List.mem_singleton] at hg; subst hg; cases hrw
      · rw [List.mem_singleton] at ha; subst ha; exact areaRW₅
  case data =>
    have hp5 := hp.of_kept kb
    have bk : ∀ sp', (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192)).currentSpace? = some sp' →
        0x419000 ≤ sp'.programBreak.start ∧ sp'.programBreak.start ≤ sp'.programBreak.current ∧
        sp'.programBreak.current < 2 ^ 63 ∧ sp'.programBreak.current % 4096 = 0 ∧
        sp'.programBreak.current = (Hm.ctx.brk + 8192).toNat := by
      intro sp' hs'
      rw [csz₅] at hs'; cases hs'
      rw [pbo, msg, pbg, msz]
      refine ⟨hz.1, ?_, ?_, ?_, rfl⟩
      · show spz.programBreak.start ≤ (Hm.ctx.brk + 8192).toNat; rw [e8]; have := hz.2.1; omega
      · show (Hm.ctx.brk + 8192).toNat < 2 ^ 63; rw [e8]; omega
      · show (Hm.ctx.brk + 8192).toNat % 4096 = 0; rw [e8]; omega
    exact hp5.toData (by simp only [newHeap, issueAvail, linkArea]) (by simp only [newHeap, issueAvail, linkArea])
      (by simp only [newHeap, issueAvail, linkArea]) fun sp' hs' =>
      ⟨(bk sp' hs').1, (bk sp' hs').2.1, (bk sp' hs').2.2.1, (bk sp' hs').2.2.2.1,
        fun _ _ => by simp only [newHeap, issueAvail, linkArea]; exact (bk sp' hs').2.2.2.2⟩
  case errno =>
    refine he.of_kept kb injo fun w hw => ?_
    rw [List.mem_singleton] at hw; subst hw
    refine ⟨by rw [e920]; unfold Memory.userLimit; omega, ?_⟩
    simp only [NumDisjoint, e920]; omega
  case sofar =>
    have fr := hf.then_kept kb injo syso.files ⟨spo, cspo⟩
      (fun w hw => by rw [List.mem_singleton] at hw; subst hw; exact w920) fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx (by unfold ctxSize; omega)⟩
    exact fr.congr (by simp only [newHeap, issueAvail, linkArea])
  case tn =>
    intro hT
    have hne : Hm.areas ≠ [] := by intro e; apply hT; unfold HeapState.tail; rw [e]; rfl
    have hA := tail_mem hne
    obtain ⟨pv, hmr⟩ := h.wf.areaRegion _ hA
    obtain ⟨pc, hcr⟩ := pre.inv.1.areaRegion _ (h.areas ▸ hA)
    have hlow := h.wf.regionsLow _ hmr
    dsimp only at hlow
    have e8' : (Hm.tail + 8).toNat = Hm.tail.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold Memory.userLimit at hlow; omega)
    have w8 : Within (Hm.tail + 8, 8) (Region.range ⟨Hm.tail, 4096, pv, .metaArea⟩) :=
      ⟨by dsimp only [Region.range]; omega, by dsimp only [Region.range]; omega⟩
    have w8c : Within (Hm.tail + 8, 8) (Region.range ⟨Hm.tail, 4096, pc, .metaArea⟩) :=
      ⟨by dsimp only [Region.range]; omega, by dsimp only [Region.range]; omega⟩
    obtain ⟨-, hwr⟩ := hm.rw _ (List.mem_append_left _ hmr) rfl
    have hwr8 : Writable c.E.code zo (Hm.tail + 8) 8 :=
      hwr.sub (by dsimp only; rw [e8']; omega) (by dsimp only; rw [e8']; omega)
    exact ⟨hwr8.memStore _ _, fun f hf => areaNext_apart h.wf.layout hA hf,
      NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (regA _ hmr),
      NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.wf.regionsCtx _ hmr),
      NumDisjoint.within w8 ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.apart _ (by simp) _ hmr),
      NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ w8 (h.apart _ (by simp) _ hmr).symm,
      _, hcr, w8c⟩
  case gout =>
    intro g hg hk
    rcases List.mem_append.1 hg with hg' | hg'
    · exact h.groupsOut g hg' hk
    · obtain ⟨o', ho⟩ := hk
      rcases List.mem_append.1 hg' with hg'' | ha
      · rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · cases hg''
        · rw [List.mem_singleton] at hg''; subst hg''; cases ho
      · rw [List.mem_singleton] at ha; subst ha; cases ho
  case gin => intro g hg _; exact List.mem_append_left _ (h.cover g hg)
  case pages =>
    have := h.pages
    show ((Hm.regions ++ (G ++ [(⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩ : Region)])).map
      Region.dataPages).sum + (Hm.spent + extra) ≤ c.H.dataPages + 2
    unfold HeapState.dataPages at this ⊢
    rw [List.map_append, List.sum_append]
    rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Region.dataPages] <;> omega

set_option maxHeartbeats 4000000 in
/-- **From block 40 after the guard `__mmap` to block 31**, from the guard's outcome on its page
(`guard_effect`): every mapping kept, a fresh page, or none. -/
theorem guard_tail {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zz zo k' : KernelData} (h : AtNew c Hm v z) (r12 : word v 12 = 0)
    (ne0 : Hm.ctx.brk ≠ 0) (ne1 : Hm.ctx.brk ≠ BitVec.allOnes 64)
    (aft : AfterGrow z zz (Hm.ctx.brk.toNat / 4096) 2 (Hm.ctx.brk + 8192))
    (hle : Hm.ctx.brk.toNat + 8192 ≤ LinuxUser.Syscalls.Memory.Range.taskSize)
    (page : (∀ x, (Memory.space k').mappingAt? x = (Memory.space zz).mappingAt? x) ∨
      (∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x → ∃ mp, (Memory.space k').mappingAt? x = some mp ∧
        (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧
        ∀ q off, Memory.location (Memory.space k') x = some (q, off) → zz.backing.nextPage ≤ q) ∨
      (∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x → (Memory.space k').mappingAt? x = none))
    (spo : Memory.space zo = Memory.space k')
    (cmG : CallMem zz zo (fun x => ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x) (mmapWrites c))
    (spaceG : ∃ sp, zo.currentSpace? = some sp ∧ RegionsOk sp ∧
      sp.programBreak = (Memory.space zz).programBreak ∧ spaceDataPages sp ≤ spaceDataPages (Memory.space zz))
    (injo : AllInjective zo) (syso : HeapSys zo) {v' w : Regs}
    (kv : ∀ i (hi : i < Reg.count), (i = 3 ∨ i = 4 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) →
      v'[i] = v[i])
    (e5 : word v' 5 = Hm.ctx.brk + 8192) (ck : CalleeSavedKept v' w) (w4 : word w 4 = c.call.rsp - 40) :
    ∃ G extra, ((G = [] ∧ extra = 1) ∨ (G = [⟨Hm.ctx.brk, 4096, .brk, .guard⟩] ∧ extra = 0)) ∧
    ∃ n v₂, n ≤ 30 ∧ StepsN image n (blk 40 Fn.__malloc_alloc_meta.b40 w zo [])
        (blk 31 Fn.__malloc_alloc_meta.b31 v₂
          (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192)) []) ∧
      AtTail c { Hm with spent := Hm.spent + extra } (Hm.ctx.brk + 4096)
        (Hm.regions ++ (G ++ [⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩])) 0 (Hm.ctx.brk + 8192) v₂
        (memStore zo (ctxAddr + BitVec.ofNat 64 920) (Hm.ctx.brk + 8192)) := by
  obtain ⟨spz, cspz, okz⟩ := h.sys.space
  have hz := h.data.brk spz cspz
  have hcur : spz.programBreak.current = Hm.ctx.brk.toNat := hz.2.2.2.2 ne0 ne1
  have hbk : Hm.ctx.brk.toNat % 4096 = 0 := by rw [← hcur]; exact hz.2.2.2.1
  have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  have e4 : (Hm.ctx.brk + 4096).toNat = Hm.ctx.brk.toNat + 4096 := by
    rw [BitVec.toNat_add]; change (Hm.ctx.brk.toNat + 4096) % 2 ^ 64 = _; omega
  have in1 : ∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x ↔
      Hm.ctx.brk.toNat ≤ x ∧ x < Hm.ctx.brk.toNat + 4096 := by
    intro x; unfold Outside BackingStore.pageSize; omega
  have in2 : ∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 2 x ↔
      Hm.ctx.brk.toNat ≤ x ∧ x < Hm.ctx.brk.toNat + 8192 := by
    intro x; unfold Outside BackingStore.pageSize; omega
  -- the calls' memory, changes in the two pages
  have cm2 : CallMem z zo (fun x => ¬ Outside (Hm.ctx.brk.toNat / 4096) 2 x) (mmapWrites c) :=
    (aft.cm.trans cmG).mono (fun x hx => hx.elim id fun h' => by rw [in1] at h'; rw [in2]; omega)
      (fun x hx w hw => hx w (by simpa using hw))
  have inN : ∀ (G : List Region), (G = [⟨Hm.ctx.brk, 4096, .brk, .guard⟩]) → ∀ x,
      ¬ Outside (Hm.ctx.brk.toNat / 4096) 2 x →
      ∃ r ∈ G ++ [(⟨Hm.ctx.brk + 4096, 4096, .brk, .metaArea⟩ : Region)], InRange r.range x := by
    intro G hG x hx
    rw [in2] at hx; subst hG
    by_cases h1 : x < Hm.ctx.brk.toNat + 4096
    · exact ⟨_, List.mem_cons_self, by unfold InRange; dsimp only [Region.range]; omega⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
        unfold InRange; dsimp only [Region.range]; rw [e4]; omega⟩
  have gIn : ∀ x, InRange (Region.range ⟨Hm.ctx.brk, 4096, .brk, .guard⟩) x →
      ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x := by
    intro x hin; unfold InRange at hin; dsimp only [Region.range] at hin; rw [in1]; omega
  -- the guard page's mapping after the growth
  have growMap : ∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x → ∃ mp,
      (Memory.space zz).mappingAt? x = some mp ∧ (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous :=
    fun x hx => by
      obtain ⟨mp, hmp, hbk', hk, -⟩ := aft.page x (by rw [in1] at hx; rw [in2]; omega)
      exact ⟨mp, hmp, hbk', hk⟩
  -- the backing store grew
  have npz : z.backing.nextPage ≤ zz.backing.nextPage := by
    obtain ⟨mp, hmp, ⟨q, hq⟩, -, -⟩ := aft.page (Hm.ctx.brk.toNat) (by rw [in2]; omega)
    have hl := LinuxUserProofs.Memory.location_of_mapping _ _ _ _ hmp hq
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (aft.newLoc _ (by rw [in2]; omega) q _ hl)
      (aft.sys.allocated.mapped _ q _ hl))
  rcases page with kept | fresh | gone
  · refine ⟨_, 0, .inr ⟨rfl, rfl⟩, guard_tail_of pre h r12 ne0 ne1 aft hle cmG spaceG injo syso
      (.inr ⟨rfl, rfl⟩) (cm2.mono (fun x hx => inN _ rfl x hx) fun _ h => h) ?_ ?_ kv e5 ck w4⟩
    · intro r hr x hin
      rw [List.mem_singleton] at hr; subst hr
      rw [spo, kept]; exact growMap x (gIn x hin)
    · intro r hr x hin q off hl
      rw [List.mem_singleton] at hr; subst hr
      rw [show Memory.location (Memory.space zo) x = Memory.location (Memory.space zz) x by
        simp only [Memory.location, AddressSpace.resolve, spo, kept]] at hl
      exact aft.newLoc x (by have := gIn x hin; rw [in1] at this; rw [in2]; omega) q off hl
  · refine ⟨_, 0, .inr ⟨rfl, rfl⟩, guard_tail_of pre h r12 ne0 ne1 aft hle cmG spaceG injo syso
      (.inr ⟨rfl, rfl⟩) (cm2.mono (fun x hx => inN _ rfl x hx) fun _ h => h) ?_ ?_ kv e5 ck w4⟩
    · intro r hr x hin
      rw [List.mem_singleton] at hr; subst hr
      obtain ⟨mp, hmp, hbk', hk, -⟩ := fresh x (gIn x hin)
      exact ⟨mp, by rw [spo]; exact hmp, hbk', hk⟩
    · intro r hr x hin q off hl
      rw [List.mem_singleton] at hr; subst hr
      obtain ⟨-, -, -, -, hq⟩ := fresh x (gIn x hin)
      rw [spo] at hl
      exact Nat.le_trans npz (hq q off hl)
  · refine ⟨[], 1, .inl ⟨rfl, rfl⟩, guard_tail_of pre h r12 ne0 ne1 aft hle cmG spaceG injo syso
      (.inl ⟨rfl, rfl⟩) (CallMem.shrink cm2 fun x hx hn => ?_) (fun r hr => by cases hr) (fun r hr => by cases hr)
      kv e5 ck w4⟩
    rw [in2] at hx
    have hg : ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x := by
      rw [in1]; refine ⟨hx.1, Classical.byContradiction fun hc => hn ⟨_, List.mem_singleton_self _, ?_⟩⟩
      unfold InRange; dsimp only [Region.range]; rw [e4]; omega
    exact ⟨by rw [spo]; exact gone x hg, aft.was x (by rw [in2]; exact hx)⟩

/-- The guard call's registers make the guard's arguments. -/
theorem guard_args {u : Regs} {b : BitVec 64} (u1 : word u 1 = 50) (u2 : word u 2 = 0) (u6 : word u 6 = 4096)
    (u7 : word u 7 = b) (u8 : word u 8 = 4294967295) (u9 : word u 9 = 0) :
    ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = guardArgs b := by
  simp only [ProvableZdr.Llama2c.Musl.Mman.mmapArgs, u1, u2, u6, u7, u8, u9, guardArgs]
  rfl

/-- **What the guard `mmap` does**, for `mmap_wrapper`: the page at the break, and its outcome. -/
theorem guard_heff {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zz : KernelData} (h : AtNew c Hm v z) (ne0 : Hm.ctx.brk ≠ 0) (ne1 : Hm.ctx.brk ≠ BitVec.allOnes 64)
    (aft : AfterGrow z zz (Hm.ctx.brk.toNat / 4096) 2 (Hm.ctx.brk + 8192))
    (hle : Hm.ctx.brk.toNat + 8192 ≤ LinuxUser.Syscalls.Memory.Range.taskSize) {u : Regs}
    (ma : ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = guardArgs Hm.ctx.brk) :
    ∀ s raw value k', Allocated s → AllInjective s → FilesApart s →
      (∃ sp, s.currentSpace? = some sp ∧ RegionsOk sp) → s.backing.nextPage = zz.backing.nextPage →
      Memory.space s = Memory.space zz → s.fileSystem = zz.fileSystem →
      (∀ b ∈ image.code, ∃ mp, (Memory.space zz).mappingAt? b.1.toNat = some mp) →
      ProvableZdr.Llama2c.Musl.Mman.MmapRaw u raw → ProvableZdr.Llama2c.Musl.Mman.MmapOutcome s raw value k' →
      ∃ P C, PageEffect s k' P C ∧
        (fun P C (_ : BitVec 64) k' => P = Hm.ctx.brk.toNat / 4096 ∧ C = 1 ∧
          ((∀ x, (Memory.space k').mappingAt? x = (Memory.space zz).mappingAt? x) ∨
          (∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x → ∃ mp, (Memory.space k').mappingAt? x = some mp ∧
            (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧
            ∀ q off, Memory.location (Memory.space k') x = some (q, off) → zz.backing.nextPage ≤ q) ∨
          (∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x → (Memory.space k').mappingAt? x = none)))
          P C value k' ∧
        (∀ w ∈ mmapWrites c, ∀ i < w.2, Outside P C (w.1.toNat + i)) ∧
        (∀ x ∈ image.code, Outside P C x.1.toNat) := by
  intro s raw value k' alloc inj files ⟨sp₀, hsp₀, ok₀⟩ np ms fs _ rawOk outc
  obtain ⟨spz, cspz, okz⟩ := h.sys.space
  have hz := h.data.brk spz cspz
  have hcur : spz.programBreak.current = Hm.ctx.brk.toNat := hz.2.2.2.2 ne0 ne1
  have hbk : Hm.ctx.brk.toNat % 4096 = 0 := by rw [← hcur]; exact hz.2.2.2.1
  have hs : 0x419000 ≤ Hm.ctx.brk.toNat := by have := hz.1; have := hz.2.1; omega
  have in1 : ∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 1 x ↔
      Hm.ctx.brk.toNat ≤ x ∧ x < Hm.ctx.brk.toNat + 4096 := by
    intro x; unfold Outside BackingStore.pageSize; omega
  have un : ∀ j < 4096, (Memory.space z).mappingAt? (Hm.ctx.brk.toNat + j) = none :=
    fun j hj => aft.was _ (by unfold Outside BackingStore.pageSize; omega)
  obtain ⟨-, -, -, -, -, winA, -, errA⟩ := h.rangeApart pre (by decide) un
  obtain ⟨task, sp, ct, cs, choice, -, hk⟩ := outc
  rw [hsp₀] at cs; cases cs
  have found : s.space? task.space = some sp₀ := by
    unfold KernelData.currentSpace? at hsp₀; rw [ct] at hsp₀; exact hsp₀
  generalize hd : Syscalls.Memory.Mmap.Arguments.decode raw = a at choice hk
  have ha : a = guardArgs Hm.ctx.brk := hd.symm.trans (rawOk.trans ma)
  subst ha; subst hk
  obtain ⟨eff, page⟩ := guard_effect ct found ok₀ alloc inj files hbk (by omega) choice
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  simp only [NumDisjoint, tb, amDepth] at winA errA
  refine ⟨_, _, eff, ⟨rfl, rfl, ?_⟩, ?_, fun x hx => ?_⟩
  · rcases page with kept | fresh | gone
    · exact .inl fun x => by rw [kept x, ms]
    · refine .inr (.inl fun x hx => ?_)
      obtain ⟨mp, hmp, hbk', hk', hq⟩ := fresh x hx
      exact ⟨mp, hmp, hbk', hk', fun q off hl => np ▸ hq q off hl⟩
    · exact .inr (.inr gone)
  · intro w hw i hi
    have hc : Outside (Hm.ctx.brk.toNat / 4096) 1 (w.1.toNat + i) ↔
        ¬ (Hm.ctx.brk.toNat ≤ w.1.toNat + i ∧ w.1.toNat + i < Hm.ctx.brk.toNat + 4096) := by
      rw [← in1]; exact Classical.not_not.symm
    rw [hc]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> (try rw [t48]) <;> (try rw [t112]) <;> omega
  · have := code_bounds x hx
    unfold Outside BackingStore.pageSize; omega

set_option maxHeartbeats 8000000 in
/-- **The guard `__mmap` through the call game**, from block 39 after block 37's growth: the call,
then block 40 to the area's tail and the return. -/
theorem seg_guard {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (r12 : word v 12 = 0)
    (ne0 : Hm.ctx.brk ≠ 0) (ne1 : Hm.ctx.brk ≠ BitVec.allOnes 64)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)} {zz : KernelData} {v' : Regs}
    {rs : List (KernelState × Decision)}
    (aft : AfterGrow z zz (Hm.ctx.brk.toNat / 4096) 2 (Hm.ctx.brk + 8192))
    (hle : Hm.ctx.brk.toNat + 8192 ≤ LinuxUser.Syscalls.Memory.Range.taskSize)
    (kv : ∀ i (hi : i < Reg.count), (i = 3 ∨ i = 4 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) →
      v'[i] = v[i])
    (df : v'[22] = c.call.args[22]) (e5 : word v' 5 = Hm.ctx.brk + 8192) (cur : zz.current = some tid) (alone : TaskAlone zz tid)
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc)
      (30 + (1 + callsBudget image "__mmap" ProvableZdr.Llama2c.Musl.Mman.mmapDFSpec 0 + 1 + 80))
      (acc ++ callsObserved obs rs) (blk 39 Fn.__malloc_alloc_meta.b39 v' zz s) := by
  have code := pre.code
  obtain ⟨spz, cspz, okz⟩ := h.sys.space
  have hz := h.data.brk spz cspz
  have hcur : spz.programBreak.current = Hm.ctx.brk.toNat := hz.2.2.2.2 ne0 ne1
  have hs : 0x419000 ≤ Hm.ctx.brk.toNat := by have := hz.1; have := hz.2.1; omega
  have in2 : ∀ x, ¬ Outside (Hm.ctx.brk.toNat / 4096) 2 x ↔
      Hm.ctx.brk.toNat ≤ x ∧ x < Hm.ctx.brk.toNat + 8192 := by
    intro x; unfold Outside BackingStore.pageSize; omega
  have off : ∀ x, (Memory.space z).mappingAt? x ≠ none → Outside (Hm.ctx.brk.toNat / 4096) 2 x := by
    intro x hx; exact Classical.byContradiction fun hc => hx (aft.was x hc)
  have offR : ∀ {a : BitVec 64} {n : Nat}, Readable z a n →
      ∀ i < n, ¬ ¬ Outside (Hm.ctx.brk.toNat / 4096) 2 (a.toNat + i) :=
    fun hr i hi hn => hn (off _ (mapped_of_readable hr i hi))
  have offCode : ∀ x ∈ c.E.code, ¬ ¬ Outside (Hm.ctx.brk.toNat / 4096) 2 x.1.toNat := by
    intro x hx hn
    have := code_bounds x (code ▸ hx)
    exact hn (by unfold Outside BackingStore.pageSize; omega)
  have outW : ∀ x, OutsideAll [] x := fun _ _ hw => by cases hw
  -- the stack window, errno and ctx.brk after the growth
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  have w112 := win st (k := 112) (n := 64) (by decide) (by decide)
  have rw48 : Readable zz (c.call.rsp - BitVec.ofNat 64 48) 8 ∧
      Writable c.E.code zz (c.call.rsp - BitVec.ofNat 64 48) 8 :=
    ⟨cm_readable aft.cm w48.1 (offR w48.1), writable_through aft.cm w48.2 (offR w48.1) offCode⟩
  have rw112 : Readable zz (c.call.rsp - BitVec.ofNat 64 112) 64 ∧
      Writable c.E.code zz (c.call.rsp - BitVec.ofNat 64 112) 64 :=
    ⟨cm_readable aft.cm w112.1 (offR w112.1), writable_through aft.cm w112.2 (offR w112.1) offCode⟩
  have errz : ErrnoOk c.E zz c.tp := by
    refine ⟨cm_readable aft.cm h.errno.1 (offR h.errno.1), ?_,
      cm_readable aft.cm h.errno.2.2.1 (offR h.errno.2.2.1),
      writable_through aft.cm h.errno.2.2.2 (offR h.errno.2.2.1) offCode⟩
    rw [cm_load aft.cm (by have := h.errno.1.1; omega) (fun i hi => offR h.errno.1 i (by omega))
      (fun _ _ => outW _)]
    exact h.errno.2.1
  have r920 := (ctx_rw h.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).1
  have l920 : memLoad zz (ctxAddr + BitVec.ofNat 64 920) 64 = Hm.ctx.brk := by
    rw [cm_load aft.cm r920.1 (offR r920) (fun _ _ => outW _)]
    exact ctx_load h.mem (by simp [HeapState.ctxFields])
  have rsp' : word v' 4 - 8 = c.call.rsp - BitVec.ofNat 64 48 := by
    rw [show word v' 4 = word v 4 from congrArg (Value.get 64) (kv 4 (by decide) (by decide)), h.frame.rsp,
      BitVec.sub_sub]; rfl
  obtain ⟨u, st39, u1, u2, u4, u6, u7, u8, u9, keep⟩ :=
    b39_call v' zz s (cm_readable aft.cm r920 (offR r920)) (by rw [rsp', ← code]; exact rw48.2)
  rw [l920] at u7
  have g (i : Nat) (hi : i < Reg.count) (h1 : i ≠ 1) (h2 : i ≠ 2) (h4 : i ≠ 4) (h6 : i ≠ 6) (h7 : i ≠ 7)
      (h8 : i ≠ 8) (h9 : i ≠ 9) : u[i] = v'[i] := keep i hi h1 h2 h4 h6 h7 h8 h9
  have tp53 : word u 53 = c.tp := by
    have := congrArg Prod.fst h.frame.ctl
    exact (congrArg (Value.get 64) ((g 53 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans (kv 53 (by decide) (by decide)))).trans (this.trans pre.fs)
  have ma := guard_args u1 u2 u6 u7 u8 u9
  have entered : Thread.enterFn image "__mmap" u (memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64))
      (.call "__malloc_alloc_meta" 40 (some ⟨64, 0x406c9e⟩) :: s) =
      some (ProvableZdr.Llama2c.Musl.Mman.mBlock 0 Fn.__mmap.b0 u (memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64))
        (.call "__malloc_alloc_meta" 40 (some ⟨64, 0x406c9e⟩) :: s)) := by
    rw [Thread.enterFn_of_func ProvableZdr.Llama2c.Musl.Mman.func___mmap]; rfl
  obtain ⟨n, t₁, path, hn, step, hfn, hst, -⟩ := steps_to_last (t := blk 39 Fn.__malloc_alloc_meta.b39 v' zz s)
    func_am (by rw [st39, entered]; simp)
  have hn' : n < 30 := by
    have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 39).length - 0) ≤ 30 := by
      decide
    exact Nat.lt_of_lt_of_le hn this
  have loc39 : ExpiryLocalImage image →
      ExpiryLocal image.code (blk 39 Fn.__malloc_alloc_meta.b39 v' zz s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 39 _ func_am rfl
  refine (CallsInvariant.steps (b := 1 + callsBudget image "__mmap" ProvableZdr.Llama2c.Musl.Mman.mmapDFSpec 0 + 1 + 80)
    loc39 path ?_).mono (by omega)
  have kb : KeptBytes zz (memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64)) [(word v' 4 - 8, 8)] :=
    KeptBytes.store zz _ _
  obtain ⟨bb, hbb⟩ := kb.eq
  have cur₀ : (memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64)).current = some tid := by rw [hbb]; exact cur
  have alone₀ : TaskAlone (memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64)) tid := by
    rw [hbb]; exact alone.of_tasks rfl
  have u4' : word u 4 = c.call.rsp - BitVec.ofNat 64 48 := u4.trans rsp'
  have entry := mmap_entry (retPc := (0x406c9e : BitVec 64)) pre aft.inj aft.sys.ready rw112 rw48 errz u4' tp53
    (by decide)
  rw [← rsp'] at entry
  obtain ⟨spg, cspg, okg⟩ := aft.sys.space
  apply SatisfiesCalls.call_cont ProvableZdr.Llama2c.Musl.Mman.mmap_df_satisfies
    (c := (⟨u, memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64)⟩ : Call)) (Nat.zero_le _) ?pre cur₀ alone₀
    (fun hi => (stepsN_expiredKernel hi (loc39 hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (by rw [step, st39, hfn, hst])
  case pre =>
    refine ⟨⟨rfl, rfl⟩, entry, ⟨spg, by rw [hbb]; exact cspg⟩, fun sp hsp => ?_,
      fun x p off hl => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbb] at hsp; change zz.currentSpace? = some sp at hsp; rw [cspg] at hsp; cases hsp; exact okg
    · rw [hbb] at hl; exact (HeapSys.of_kept aft.sys kb).allocated.mapped x p off (by rw [hbb]; exact hl)
    · rw [ma]; exact .inr rfl
    · rw [u9]; decide
    · intro _
      rw [ma]
      change LinuxUser.Syscalls.Errno.restartCode? Hm.ctx.brk = none
      apply restartCode?_eq_none_of_lt
      have limit : LinuxUser.Syscalls.Memory.Range.taskSize < 2^64 - 516 := by decide
      omega
    · intro _ x hx
      rw [u7, u6, show LinuxUser.Syscalls.Memory.Range.pageCount (4096 : BitVec 64) = 1 from rfl]
      have un : ∀ j < 4096, (Memory.space z).mappingAt? (Hm.ctx.brk.toNat + j) = none :=
        fun j hj => aft.was _ (by rw [in2]; omega)
      obtain ⟨-, -, -, -, -, winA, tpA, errA⟩ := h.rangeApart pre (by decide) un
      have hs0 := pre.stack.1
      unfold amDepth at hs0
      have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
      have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
        ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
      have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
        ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
      obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
      simp only [NumDisjoint, tb, amDepth] at winA tpA errA
      have ldtp : memLoad (memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64)) c.tp 64 = c.tp := by
        rw [kb.load_disj aft.inj (by omega) (fun w hw => by
          rw [List.mem_singleton] at hw; subst hw
          refine ⟨by rw [rsp']; exact rw48.1.1, ?_⟩
          simp only [NumDisjoint]; rw [rsp', t48]; omega)]
        exact errz.2.1
      have slot : Musl.errnoSlotOf u (memStore zz (word v' 4 - 8) (0x406c9e : BitVec 64)) = errnoAddr c.tp := by
        unfold Musl.errnoSlotOf Musl.errnoSlot
        change memLoad _ (word u 53) 64 + 0x34 = _
        rw [tp53, ldtp]; rfl
      have e112 : c.call.rsp - BitVec.ofNat 64 48 - BitVec.ofNat 64 ProvableZdr.Llama2c.Musl.Mman.mmapDepth =
          c.call.rsp - BitVec.ofNat 64 112 := by rw [BitVec.sub_sub]; rfl
      unfold ProvableZdr.Llama2c.Musl.Mman.MmapKept at hx
      rw [u4', tp53, slot, e112, t112, t48] at hx
      unfold Outside BackingStore.pageSize
      rcases hx with ⟨y, hy, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := code_bounds y hy; omega
      · omega
      · omega
      · omega
  · rintro o rs' ⟨post, wrapperDF⟩
    have pushDF : u[22] = v'[22] := by apply g <;> decide
    have outDF : o.values[22] = c.call.args[22] := wrapperDF.trans (pushDF.trans df)
    rw [rsp'] at post
    obtain ⟨_, P, C, -, k', ⟨hP, hC, page⟩, -, spo, cmG, spaceG, -, injo, syso, tag, regs, ck⟩ :=
      mmap_wrapper pre aft.inj aft.sys rw112 rw48 errz u4' tp53 (aft.cm.kernel.current.trans h.sofar.kernel.current)
        (by rw [ma]; exact .inl rfl) (by rw [ma]) (by rw [ma])
        (by rw [ma]; exact .inr rfl)
        (fun ⟨_, refused⟩ => by
          obtain ⟨hl, -⟩ := refused; change 0x7ffffffffffffffe < word u 6 at hl; rw [u6] at hl
          exact absurd hl (by decide))
        (guard_heff pre h ne0 ne1 aft hle ma) post
    have site : HeapMmapSite u := ⟨by rw [ma]; exact .inl rfl, by rw [ma]; exact .inr rfl,
      by rw [ma], by rw [ma]⟩
    have shape := mmap_wrapper_siteReplies (c := c) (aft.cm.kernel.current.trans h.sofar.kernel.current)
      site (by rw [ma]; exact fun _ => hs) post
    subst hP hC
    have ck' : CalleeSavedKept v' o.values := by
      have gw (i : Nat) (hi : i < Reg.count) (h1 : i ≠ 1) (h2 : i ≠ 2) (h4 : i ≠ 4) (h6 : i ≠ 6) (h7 : i ≠ 7)
          (h8 : i ≠ 8) (h9 : i ≠ 9) : word u i hi = word v' i hi :=
        congrArg (Value.get 64) (g i hi h1 h2 h4 h6 h7 h8 h9)
      refine ⟨ck.1.trans (gw 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)),
        ck.2.1.trans (gw 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)),
        ck.2.2.1.trans (gw 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)),
        ck.2.2.2.1.trans (gw 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)),
        ck.2.2.2.2.1.trans (gw 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)),
        ck.2.2.2.2.2.1.trans (gw 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)),
        ck.2.2.2.2.2.2.trans (ProvableZdr.Llama2c.savedControls_of_eq
          (gw 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by rw [g 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)]))⟩
    obtain ⟨G, extra, -, nn, v₂, hnn, p31, att⟩ :=
      guard_tail pre h r12 ne0 ne1 aft hle page spo cmG spaceG injo syso kv e5 ck' regs
    obtain ⟨of, ex, post'⟩ := area_tail pre att
    rw [hfn, hst]
    refine ⟨_, ret_call_next image "__malloc_alloc_meta" 40 _ s o _ (Fn.__malloc_alloc_meta.b40 place___malloc_alloc_meta)
      (by rw [tag]; simp [Frame.accepts]) func_am rfl, ?_⟩
    have ex' : ExecWithin image 80 (blk 40 Fn.__malloc_alloc_meta.b40 o.values o.store []) of :=
      (ProvableZdr.Llama2c.StepsLe.exec ⟨nn, hnn, p31⟩ ex).mono (by omega)
    have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := amSiteSpec) (c := c) (s := s) (acc := acc) (rs := rs ++ rs')
      (L := L) (tid := tid) (obs := obs) (t := blk 40 Fn.__malloc_alloc_meta.b40 o.values o.store []) ex' rfl
      (fun loc => loc "__malloc_alloc_meta" _ 40 _ func_am rfl)
      ⟨fun r hr => (List.mem_append.1 hr).elim (hrs r) (shape r), _, post',
        (congrArg (Value.get 1) ((returnFlag (b := 40) (body := Fn.__malloc_alloc_meta.b40) rfl ex').trans outDF)).trans pre.df⟩ (amPost_kept c (rs ++ rs'))
    rw [callsObserved_append, ← List.append_assoc] at seg
    exact seg
  · intro _ _ _ hex; exact hex.elim

/-- The budget of the guard path from block 39. -/
noncomputable abbrev guardBudget : Nat := 30 + (1 + callsBudget image "__mmap" ProvableZdr.Llama2c.Musl.Mman.mmapDFSpec 0 + 1 + 80)

set_option maxHeartbeats 4000000 in
/-- **Path (v), the break, through the call game**, from block 21 (no area in the reserve):
`ctx.brk = -1` goes on to block 27; `ctx.brk = 0` asks `brk(0)`, grows two pages and maps the
guard (`seg_brk34`, `seg_brk37`, `seg_guard`); otherwise it grows a page (`seg_brk24`). A failed
growth goes on to block 27 (`h27`, path vi). -/
theorem seg_brk {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (df : v[22] = c.call.args[22]) (r12 : word v 12 = 0) (cnt0 : Hm.ctx.availMetaAreaCount = 0)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)}
    (cur : z.current = some tid) (alone : TaskAlone z tid) {rs : List (KernelState × Decision)}
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) {B : Nat}
    (h27 : ∀ Hm' v' z' rs', AtNew c Hm' v' z' → Hm'.ctx.availMetaAreaCount = 0 → word v' 12 = 0 →
      Hm'.ctx.brk = BitVec.allOnes 64 → z'.current = some tid → TaskAlone z' tid →
      (∀ r ∈ rs', SiteReply c.E c.call.mem.current r) → v'[22] = c.call.args[22] →
      CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) B (acc ++ callsObserved obs rs')
        (blk 27 Fn.__malloc_alloc_meta.b27 v' z' s)) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc)
      (60 + max B (max (30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2)) (30 + (max 80 (30 + B) + 2))))
      (acc ++ callsObserved obs rs) (blk 21 Fn.__malloc_alloc_meta.b21 v z s) := by
  have hB : B ≤ max B (max (30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2))
      (30 + (max 80 (30 + B) + 2))) := Nat.le_max_left _ _
  have h34 : 30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2) ≤ max B
      (max (30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2)) (30 + (max 80 (30 + B) + 2))) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h24 : 30 + (max 80 (30 + B) + 2) ≤ max B
      (max (30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2)) (30 + (max 80 (30 + B) + 2))) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  generalize max B (max (30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2))
    (30 + (max 80 (30 + B) + 2))) = M at hB h34 h24 ⊢
  have r920 := (ctx_rw h.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).1
  have l920 : memLoad z (ctxAddr + BitVec.ofNat 64 920) 64 = Hm.ctx.brk :=
    ctx_load h.mem (by simp [HeapState.ctxFields])
  obtain ⟨v₁, st21, a0, k₁⟩ := b21_step v z s r920
  rw [l920] at st21 a0
  have loc21 : ExpiryLocalImage image →
      ExpiryLocal image.code (blk 21 Fn.__malloc_alloc_meta.b21 v z s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 21 _ func_am rfl
  have n21 : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 21).length - 0) ≤ 30 := by
    decide
  have n22 : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 22).length - 0) ≤ 30 := by
    decide
  have g1 (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h19 : i ≠ 19) : v₁[i] = v[i] := k₁ i hi h0 h19
  have h₁ := h.regs (g1 3 (by decide) (by decide) (by decide)) (g1 4 (by decide) (by decide) (by decide))
    (g1 13 (by decide) (by decide) (by decide)) (g1 14 (by decide) (by decide) (by decide))
    (g1 15 (by decide) (by decide) (by decide)) (g1 39 (by decide) (by decide) (by decide))
    (g1 53 (by decide) (by decide) (by decide))
  have r12₁ : word v₁ 12 = 0 := by
    rw [show word v₁ 12 = word v 12 from congrArg (Value.get 64) (g1 12 (by decide) (by decide) (by decide)), r12]
  by_cases e1 : Hm.ctx.brk = BitVec.allOnes 64
  · rw [if_pos e1] at st21
    have p21 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st21
    refine (CallsInvariant.steps (b := B) loc21 p21 (h27 Hm v₁ z rs h₁ cnt0 r12₁ e1 cur alone hrs
      ((pathFlag (b := 21) (body := Fn.__malloc_alloc_meta.b21) rfl p21).trans df))).mono ?_
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 21).length - 0) + B ≤ 60 + M
    omega
  · rw [if_neg e1] at st21
    have p21 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st21
    obtain ⟨v₂, st22, k₂⟩ := b22_step v₁ z s
    have g2 (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h19 : i ≠ 19) : v₂[i] = v[i] :=
      (k₂ i hi h19).trans (k₁ i hi h0 h19)
    have h₂ := h.regs (g2 3 (by decide) (by decide) (by decide)) (g2 4 (by decide) (by decide) (by decide))
      (g2 13 (by decide) (by decide) (by decide)) (g2 14 (by decide) (by decide) (by decide))
      (g2 15 (by decide) (by decide) (by decide)) (g2 39 (by decide) (by decide) (by decide))
      (g2 53 (by decide) (by decide) (by decide))
    have r12₂ : word v₂ 12 = 0 := by
      rw [show word v₂ 12 = word v 12 from congrArg (Value.get 64) (g2 12 (by decide) (by decide) (by decide)), r12]
    by_cases e0 : Hm.ctx.brk = 0
    · rw [if_pos (by rw [a0]; exact e0)] at st22
      have p22 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st22
      refine (CallsInvariant.steps (b := 30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2)) loc21
        (p21.trans p22) (seg_brk34 pre h₂ ((pathFlag (b := 21) (body := Fn.__malloc_alloc_meta.b21) rfl (p21.trans p22)).trans df) r12₂ cnt0 cur alone hrs
          (fun Hm' v' z' rs' h' c0 r12' n0 n1 e0' e5' e7' cur' alone' hrs' df' =>
            seg_brk37 pre h' df' r12' c0 n0 n1 e0' e5' e7' cur' alone' hrs' h27
              (fun zz v'' rs'' aft hle kv e5'' czz azz hrs'' df'' =>
                seg_guard pre h' r12' n0 n1 aft hle kv df'' e5'' czz azz hrs'')))).mono ?_
      show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 21).length - 0) +
        max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 22).length - 0) +
        (30 + (30 + (max (30 + guardBudget) (30 + B) + 2) + 2)) ≤ 60 + M
      omega
    · rw [if_neg (by rw [a0]; exact e0)] at st22
      have p22 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st22
      have a0₂ : word v₂ 0 = Hm.ctx.brk := by
        rw [show word v₂ 0 = word v₁ 0 from congrArg (Value.get 64) (k₂ 0 (by decide) (by decide)), a0]
      refine (CallsInvariant.steps (b := 30 + (max 80 (30 + B) + 2)) loc21 (p21.trans p22)
        (seg_brk24 pre h₂ ((pathFlag (b := 21) (body := Fn.__malloc_alloc_meta.b21) rfl (p21.trans p22)).trans df) r12₂ cnt0 a0₂ e0 e1 cur alone hrs h27)).mono ?_
      show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 21).length - 0) +
        max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 22).length - 0) +
        (30 + (max 80 (30 + B) + 2)) ≤ 60 + M
      omega

end ProvableZdr.Mallocng.AM
