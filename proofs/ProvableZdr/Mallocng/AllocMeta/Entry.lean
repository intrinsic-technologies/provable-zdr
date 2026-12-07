import ProvableZdr.Mallocng.AllocMeta.PathMmap
import ProvableZdr.Mallocng.AllocMeta.PathDeq
import ProvableZdr.Mallocng.AllocMeta.PathInit
import ProvableZdr.Mallocng.MemRelease

/-!
# `__malloc_alloc_meta`: the entry and the contract through the kernel

The run from the entry: the prologue (`am_prologue`), `get_random_secret` when `init_done = 0`
(path (i), `init_path`) or the entry's heap otherwise (`mid_done`), then block 1:

- `free_meta_head ≠ 0`: path (ii), the dequeue (`dequeue_path`);
- `avail_meta_count ≠ 0`: path (iii), the next slot of the tail area (`issue_path`);
- `avail_meta_area_count ≠ 0`: the reserve's next page after `__mprotect` (`seg_res`, block 18;
  the reserve is page-aligned, so block 17's alignment test goes to block 18);
- otherwise a new area from `brk` or a new `mmap` reserve (`seg_new`, block 21).

`am_satisfies_sites` assembles these into `SatisfiesCalls image "__malloc_alloc_meta" amSiteSpec`.
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes StepsLe StepsLe.blockAt
  StepsLe.trans)

/-! ## The state at block 1 -/

/-- The state at block 1 survives a register update keeping RSP, R13–R15, MXCSR and FS. -/
theorem AmMid.regs {c : HeapCall} {H₁ : HeapState} {v v' : Regs} {z : KernelData} (mid : AmMid c H₁ v z)
    (k : ∀ i (hi : i < Reg.count), (i = 4 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) → v'[i] = v[i]) :
    AmMid c H₁ v' z :=
  ⟨mid.frame.regs (k 4 (by decide) (by decide)) (k 13 (by decide) (by decide))
      (k 14 (by decide) (by decide)) (k 15 (by decide) (by decide)) (k 39 (by decide) (by decide))
      (k 53 (by decide) (by decide)), mid.wf, mid.mem, mid.data, mid.inj, mid.kept, mid.init, mid.rel⟩

/-- With `init_done ≠ 0`, the state at block 1 after the prologue: the entry's heap. -/
theorem mid_done {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) (h1 : c.H.ctx.initDone ≠ 0)
    {v : Regs} (fr : AmFrame c.call v (push3 c.call.mem c.call.args))
    (kb : KeptBytes c.call.mem (push3 c.call.mem c.call.args) [(c.call.rsp - BitVec.ofNat 64 24, 24)]) :
    AmMid c c.H v (push3 c.call.mem c.call.args) := by
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have lowR := pre.ret.1.1
  have sa := pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)
  have c0 := ctxAddr_toNat
  have hwf := pre.inv.1
  refine ⟨fr, hwf, ?_, pre.inv.2.2.of_kept kb, pre.inj.of_space kb.space, ?_,
    hwf.init.resolve_left h1, .inl rfl⟩
  · refine pre.inv.2.1.frame pre.inj kb fun w hw => ?_
    rw [List.mem_singleton] at hw; subst hw
    refine ⟨by simp only [t24]; omega, fun f hf => ?_⟩
    rcases HeapState.fields_cases hf with hc | hw
    · obtain ⟨h1', h2'⟩ := ctxField_within hc
      have sac := sa.1
      simp only [NumDisjoint, tb, amDepth, ctxSize, c0, Field.range] at sac h1' h2' ⊢
      rw [t24]; omega
    · have := fieldsWithout_apart_range hwf.layout sa.2.1 sa.2.2 hw
      simp only [NumDisjoint, tb, amDepth, t24] at this ⊢; omega
  · exact (KeptBytes.refl c.call.mem _).absorb kb fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp only [t24, tb]; omega,
        by simp only [t24, tb, amDepth]; omega, by simp only [tb, amDepth]; omega⟩

/-- **The state at block 16 or 21** (no free meta, no slot left in the tail area) from the state
at block 1. -/
theorem AmMid.atNew {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ : HeapState} {v : Regs}
    {z : KernelData} (mid : AmMid c H₁ v z) (cnt : H₁.ctx.availMetaCount = 0) (rbx : word v 3 = 0) :
    AtNew c H₁ v z := by
  obtain ⟨sA, sM, sF, sR, sS, sReg, sB⟩ := mid.same
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by have := pre.stack.1; unfold amDepth at this; exact this)
  have tls := pre.tlsApart.1
  have ta := pre.scratchApart (c.tp, 8) (by simp)
  have c0 := ctxAddr_toNat
  have tac := ta.1
  simp only [NumDisjoint, tb, amDepth, ctxSize, c0] at tls tac
  refine ⟨mid.frame, mid.wf, mid.mem, mid.data, pre.sys.of_kept mid.kept, mid.inj, ?_, ?_,
    ⟨mid.kept.readable pre.stack.2.1, mid.kept.writable pre.stack.2.2⟩, ?_, ?_, mid.init, cnt, rbx,
    sM, sS, sR, sF, sB, ?_, ?_, sA, ?_, mid.bytes pre, by rw [sReg]; exact AmPlacement.refl c.H c.call.mem⟩
  · refine pre.errno.of_kept mid.kept pre.inj fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by rw [c0]; unfold ctxSize Memory.userLimit; omega, by simp only [NumDisjoint, c0, ctxSize]; omega⟩
    · exact ⟨pre.stack.2.1.1, by simp only [NumDisjoint, tb, amDepth]; omega⟩
  · refine HeapFrameW.of_kept (code := c.E.code) mid.kept pre.inj pre.sys.files
      (pre.sys.space.imp fun _ h => h.1) (fun w hw => ?_) (fun w hw => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact pre.inv.2.1.ctxRW.2
      · exact pre.stack.2.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact .inl ⟨_, by simp [amWrites], within_refl _⟩
      · exact .inl ⟨_, by simp [amWrites], within_refl _⟩
  · intro w hw r hr
    rw [sReg] at hr
    exact (pre.scratchApart w hw).2.1 r hr
  · intro r hr; rw [sReg]; exact hr
  · intro g hg _; rw [sReg] at hg; exact hg
  · show (H₁.regions.map Region.dataPages).sum + H₁.spent ≤
      (c.H.regions.map Region.dataPages).sum + c.H.spent
    rw [sReg, mid.spent]; exact Nat.le_refl _
  · intro r hr _; rw [sReg] at hr; exact hr


/-! ## From block 13 -/

/-- The budget of paths (v) and (vi) from block 21 (`seg_new`). -/
noncomputable def amNewBudget : Nat :=
  60 + max mmapBudget (max (30 + (30 + (max (30 + guardBudget) (30 + mmapBudget) + 2) + 2))
    (30 + (max 80 (30 + mmapBudget) + 2)))

/-- The budget of the reserve path from block 18 (`seg_res`). -/
noncomputable def amResBudget : Nat :=
  30 + (1 + callsBudget image "__mprotect" ProvableZdr.Llama2c.Musl.Mman.mprotectDFSpec 0 + 1 + 80)

/-- An `alloc_meta` run that returned without a call, from a thread with an empty stack. -/
theorem seg_pure {c : HeapCall} {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {s : List (Frame KernelData)} {b B : Nat}
    {body : Placement → Body KernelData} {v : Regs} {z : KernelData}
    {o : CFG.Output Value KernelData Reg.count} {H' : HeapState}
    (found : (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).blocks b = some (body place___malloc_alloc_meta))
    (df : v[22] = c.call.args[22]) (clear : c.call.args[22].get 1 = 0)
    (loc : ExpiryLocalImage image → ExpiryLocal image.code (blk b body v z []).cursor.body)
    (ex : ExecWithin image B (blk b body v z []) o) (post : AmHeapPost c o H') :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) B acc (blk b body v z s) := by
  have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := amSiteSpec) (c := c) (s := s) (acc := acc) (rs := [])
    (L := L) (tid := tid) (obs := obs) (t := blk b body v z []) ex rfl loc
    ⟨fun r hr => by simp at hr, H', post,
        (congrArg (Value.get 1) ((returnFlag found ex).trans df)).trans clear⟩ (amPost_kept c [])
  simp only [callsObserved, List.flatMap_nil, List.append_nil] at seg
  exact seg

theorem ofNat_count_ne {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H) (h : 0 < H.ctx.availMetaAreaCount) :
    BitVec.ofNat 64 H.ctx.availMetaAreaCount ≠ 0 := by
  have hlow := hwf.regionsLow _ (hwf.reserve h)
  have hu : Memory.userLimit = 2 ^ 47 := rfl
  intro h0
  have e := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat] at e
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  rw [z0] at e
  dsimp only at hlow
  omega

theorem low12_zero {p : BitVec 64} (h : p.toNat % 4096 = 0) : p.setWidth 32 &&& 4095 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth,
    show (4095 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have z0 : (0 : BitVec 32).toNat = 0 := rfl
  rw [z0]
  omega

/-- **From block 13** (no free meta, RBX = 0): path (iii), the reserve path or a new area. -/
theorem seg_b13 {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ : HeapState} {v : Regs}
    {z : KernelData} (mid : AmMid c H₁ v z) (df : v[22] = c.call.args[22]) (rbx : word v 3 = 0)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)} (cur : z.current = some tid) (alone : TaskAlone z tid) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc)
      (max 20 (30 + max amNewBudget amResBudget)) acc (blk 13 Fn.__malloc_alloc_meta.b13 v z s) := by
  have hm := mid.mem
  have hwf := mid.wf
  have loc13 : ExpiryLocalImage image → ExpiryLocal image.code (blk 13 Fn.__malloc_alloc_meta.b13 v z s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 13 _ func_am rfl
  by_cases hc : 0 < H₁.ctx.availMetaCount
  · obtain ⟨o, ex, post⟩ := issue_path pre mid hc
    exact (seg_pure rfl df pre.df (fun loc => loc "__malloc_alloc_meta" _ 13 _ func_am rfl) ex post).mono (by omega)
  have hc0 : H₁.ctx.availMetaCount = 0 := by omega
  obtain ⟨v₂, st13, -, k13⟩ := b13_step v z s (ctx_rw hm (by decide)).1
  have l32 : memLoad z (ctxAddr + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 H₁.ctx.availMetaCount :=
    ctx_load hm (by simp [HeapState.ctxFields])
  rw [l32, hc0, if_pos (show BitVec.ofNat 64 0 = (0 : BitVec 64) from rfl)] at st13
  obtain ⟨v₃, st16, e12, k16⟩ := b16_step v₂ z s (ctx_rw hm (by decide)).1
  have l40 : memLoad z (ctxAddr + BitVec.ofNat 64 40) 64 = BitVec.ofNat 64 H₁.ctx.availMetaAreaCount :=
    ctx_load hm (by simp [HeapState.ctxFields])
  rw [l40] at st16 e12
  have mid₃ : AmMid c H₁ v₃ z := mid.regs fun i hi hs => by
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (k16 _ hi (by decide) (by decide)).trans (k13 _ hi (by decide) (by decide))
  have rbx₃ : word v₃ 3 = 0 := by
    rw [show word v₃ 3 = word v 3 from congrArg (Value.get 64)
      ((k16 3 (by decide) (by decide) (by decide)).trans (k13 3 (by decide) (by decide) (by decide))), rbx]
  have df₃ : v₃[22] = c.call.args[22] :=
    (k16 22 (by decide) (by decide) (by decide)).trans ((k13 22 (by decide) (by decide) (by decide)).trans df)
  have new := mid₃.atNew pre hc0 rbx₃
  by_cases hr : H₁.ctx.availMetaAreaCount = 0
  · rw [hr] at st16 e12
    rw [if_pos (show BitVec.ofNat 64 0 = (0 : BitVec 64) from rfl)] at st16
    have seg := seg_new pre new df₃ e12 hr cur alone (s := s) (acc := acc) (obs := obs) (L := L) (rs := [])
      (fun r hr => by simp at hr)
    simp only [callsObserved, List.flatMap_nil, List.append_nil] at seg
    obtain ⟨k, hk, path⟩ := (StepsLe.blockAt (n := 10) func_am st13 (by decide)).trans
      (StepsLe.blockAt (n := 10) func_am st16 (by decide))
    replace seg := seg.mono (m := amNewBudget) (by unfold amNewBudget; exact Nat.le_refl _)
    exact (CallsInvariant.steps loc13 path seg).mono (by omega)
  have hpos : 0 < H₁.ctx.availMetaAreaCount := by omega
  rw [if_neg (ofNat_count_ne hwf hpos)] at st16
  obtain ⟨v₄, st17, e5, -, k17⟩ := b17_step v₃ z s (ctx_rw hm (by decide)).1
  have l72 : memLoad z (ctxAddr + BitVec.ofNat 64 72) 64 = H₁.ctx.availMetaAreas :=
    ctx_load hm (by simp [HeapState.ctxFields])
  rw [l72, if_pos (low12_zero (hwf.reserveAligned hpos))] at st17
  rw [l72] at e5
  have mid₄ : AmMid c H₁ v₄ z := mid₃.regs fun i hi hs => by
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact k17 _ hi (by decide) (by decide) (by decide)
  have rbx₄ : word v₄ 3 = 0 := by
    rw [show word v₄ 3 = word v₃ 3 from congrArg (Value.get 64)
      (k17 3 (by decide) (by decide) (by decide) (by decide)), rbx₃]
  have res := (mid₄.atNew pre hc0 rbx₄).toRes hpos e5
  have seg := seg_res pre res ((k17 22 (by decide) (by decide) (by decide) (by decide)).trans df₃) cur alone (s := s) (acc := acc) (obs := obs) (L := L) (rs := [])
    (fun r hr => by simp at hr)
  simp only [callsObserved, List.flatMap_nil, List.append_nil] at seg
  obtain ⟨k, hk, path⟩ := ((StepsLe.blockAt (n := 10) func_am st13 (by decide)).trans
    (StepsLe.blockAt (n := 10) func_am st16 (by decide))).trans
    (StepsLe.blockAt (n := 10) func_am st17 (by decide))
  replace seg := seg.mono (m := amResBudget) (by unfold amResBudget; exact Nat.le_refl _)
  exact (CallsInvariant.steps loc13 path seg).mono (by omega)

/-- The budget from block 1. -/
noncomputable def amB1Budget : Nat := 10 + max 40 (max 20 (30 + max amNewBudget amResBudget))

/-- **From block 1**: path (ii) or `seg_b13`. -/
theorem seg_b1 {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ : HeapState} {v : Regs}
    {z : KernelData} (mid : AmMid c H₁ v z) (df : v[22] = c.call.args[22])
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)} (cur : z.current = some tid) (alone : TaskAlone z tid) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) amB1Budget acc
      (blk 1 Fn.__malloc_alloc_meta.b1 v z s) := by
  have hm := mid.mem
  have loc1 : ExpiryLocalImage image → ExpiryLocal image.code (blk 1 Fn.__malloc_alloc_meta.b1 v z s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 1 _ func_am rfl
  obtain ⟨v₁, st1, e3, k1⟩ := b1_step v z s (ctx_rw hm (by decide)).1
  have l16 : memLoad z (ctxAddr + BitVec.ofNat 64 16) 64 = H₁.freeHead :=
    ctx_load hm (by simp [HeapState.ctxFields])
  rw [l16] at st1 e3
  have mid₁ : AmMid c H₁ v₁ z := mid.regs fun i hi hs => by
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact k1 _ hi (by decide) (by decide)
  have df₁ : v₁[22] = c.call.args[22] := (k1 22 (by decide) (by decide) (by decide)).trans df
  by_cases hf : H₁.freeHead = 0
  · rw [if_pos hf] at st1
    rw [hf] at e3
    obtain ⟨k, hk, path⟩ := StepsLe.blockAt (n := 10) func_am st1 (by decide)
    exact (CallsInvariant.steps loc1 path (seg_b13 pre mid₁ df₁ e3 cur alone)).mono
      (by unfold amB1Budget; omega)
  · rw [if_neg hf] at st1
    have hne : H₁.frees ≠ [] := by
      intro h; apply hf; simp [HeapState.freeHead, HeapState.freeAddrs, h]
    obtain ⟨o, ex, post⟩ := dequeue_path pre mid₁ e3 hne
    obtain ⟨k, hk, path⟩ := StepsLe.blockAt (n := 10) func_am st1 (by decide)
    exact (CallsInvariant.steps loc1 path
      (seg_pure rfl df₁ pre.df (fun loc => loc "__malloc_alloc_meta" _ 2 _ func_am rfl) ex post)).mono
      (by unfold amB1Budget; omega)


/-! ## The contract -/

/-- The budget from the entry. -/
noncomputable def amBudget : Nat := 10 + (14 + 80 * 64) + amB1Budget

theorem initDone_load {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) :
    memLoad c.call.mem (ctxAddr + 8) 32 = c.H.ctx.initDone := by
  have hF : HeapState.ctxField 0x8 4 (c.H.ctx.initDone.setWidth 64) ∈ c.H.fields := by
    unfold HeapState.fields; simp [HeapState.ctxFields]
  have := (pre.inv.2.1.fields _ hF).2
  simpa [HeapState.ctxField] using this

/-- **`alloc_meta` satisfies its contract through the kernel.** -/
theorem am_satisfies_sites : SatisfiesCalls image "__malloc_alloc_meta" amSiteSpec := by
  intro limit
  refine ⟨amBudget, ?_⟩
  rintro c args m - pre s
  obtain ⟨rfl, rfl⟩ := pre.holds
  have entered : Thread.enterFn image "__malloc_alloc_meta" c.call.args c.call.mem s =
      some (blk 0 Fn.__malloc_alloc_meta.b0 c.call.args c.call.mem s) := by
    rw [Thread.enterFn_of_func func_am]; rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  have loc0 : ExpiryLocalImage image →
      ExpiryLocal image.code (blk 0 Fn.__malloc_alloc_meta.b0 c.call.args c.call.mem s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 0 _ func_am rfl
  obtain ⟨v, st0, fr, kb, keep⟩ := am_prologue pre s
  rw [initDone_load pre] at st0
  by_cases h0 : c.H.ctx.initDone = 0
  · rw [if_pos h0] at st0
    obtain ⟨v', z', sec, p₁, mid⟩ := init_path pre h0 s fr kb keep
    obtain ⟨b, hb⟩ := mid.kept.eq
    have cur : z'.current = some tid := by rw [hb]; exact taskEntry.current
    have alone : TaskAlone z' tid := by rw [hb]; exact taskEntry.alone.of_tasks rfl
    obtain ⟨k, hk, path⟩ := (StepsLe.blockAt (n := 10) func_am st0 (by decide)).trans p₁
    exact (CallsInvariant.steps loc0 path (seg_b1 pre mid (pathFlag (b := 0) (body := Fn.__malloc_alloc_meta.b0) rfl path) cur alone)).mono
      (by unfold amBudget; omega)
  · rw [if_neg h0] at st0
    have mid := mid_done pre h0 fr kb
    obtain ⟨b, hb⟩ := mid.kept.eq
    have cur : (push3 c.call.mem c.call.args).current = some tid := by rw [hb]; exact taskEntry.current
    have alone : TaskAlone (push3 c.call.mem c.call.args) tid := by
      rw [hb]; exact taskEntry.alone.of_tasks rfl
    obtain ⟨k, hk, path⟩ := StepsLe.blockAt (n := 10) func_am st0 (by decide)
    exact (CallsInvariant.steps loc0 path (seg_b1 pre mid (pathFlag (b := 0) (body := Fn.__malloc_alloc_meta.b0) rfl path) cur alone)).mono
      (by unfold amBudget; omega)

theorem am_satisfies : SatisfiesCalls image "__malloc_alloc_meta" amSpec := by
  intro limit
  obtain ⟨n,body⟩ := am_satisfies_sites limit
  refine ⟨n,?_⟩
  intro c args m small pre stack
  obtain ⟨t,enter,run⟩ := body c args m small pre stack
  refine ⟨t,enter,fun K L tid current only α obs acc => ?_⟩
  apply ProvableZdr.Llama2c.Calls.mapEnd (run K L tid current only α obs acc)
  intro seen u finish
  rcases finish.returnOrStop with ⟨o,rs,ret,post,log⟩ | stop
  · exact CallsEnd.of_returnThread ret ⟨fun r hr => (post.1 r hr).1,post.2⟩ log
  · exact .inr stop

end ProvableZdr.Mallocng.AM
