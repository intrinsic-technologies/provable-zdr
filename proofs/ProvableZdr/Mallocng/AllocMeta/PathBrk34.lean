import ProvableZdr.Mallocng.AllocMeta.PathBrk

/-!
# `alloc_meta`'s first `brk` (path v, block 34)

With `ctx.brk = 0` (no `brk` yet), block 34 asks `brk(0)`, which answers the break (an address below
the start changes nothing). The break is page-aligned (`HeapData.brk`), so block 36's rounding keeps
it and stores it as `ctx.brk`: the state at block 16 again, with `ctx.brk` the break
(`AtNew.setBrk`), and block 37 asks `brk(ctx.brk + 8192)` (`seg_brk34`, with block 37 as a
hypothesis).
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.Basic.Space (Outside)

/-- Block 36's rounding keeps an aligned break. -/
theorem brkAlign_of_aligned {x : BitVec 64} (h : x.toNat % 4096 = 0) : brkAlign x = x := by
  unfold brkAlign
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_neg,
    show (4095 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := x.isLt
  omega

/-- **A store of `ctx.brk`** keeps the state at block 16 when the value is 0, -1 or aligned, and,
when it is neither 0 nor -1, the break. -/
theorem AtNew.setBrk {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (val : BitVec 64)
    (ok : val = 0 ∨ val = BitVec.allOnes 64 ∨ val.toNat % 4096 = 0)
    (sync : val ≠ 0 → val ≠ BitVec.allOnes 64 → ∀ sp, z.currentSpace? = some sp →
      sp.programBreak.current = val.toNat) :
    AtNew c { Hm with ctx := { Hm.ctx with brk := val } } v
      (memStore z (ctxAddr + BitVec.ofNat 64 920) val) := by
  have kb : KeptBytes z (memStore z (ctxAddr + BitVec.ofNat 64 920) val)
      [(ctxAddr + BitVec.ofNat 64 920, 8)] := KeptBytes.store z _ _
  obtain ⟨bb, hbb⟩ := kb.eq
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have hs24 : 24 ≤ c.call.rsp.toNat := by omega
  have sa := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  have ta := (pre.scratchApart (c.tp, 8) (by simp)).1
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 := ProvableZdr.Llama2c.rsp_sub_toNat hs24
  have e920 := ctxWord_toNat (off := 920) (by unfold CtxWord ctxSize; omega)
  simp only [NumDisjoint, ctxAddr_toNat, ctxSize, tb, amDepth] at sa ta
  have w920 : Writable c.E.code z (ctxAddr + BitVec.ofNat 64 920) 8 :=
    (ctx_rw h.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).2
  refine ⟨h.frame.kept kb h.inj hs24 fun w hw => ?_, h.wf.setBrk _ ok,
    HeapMem.setBrk h.wf.layout h.mem h.inj _, ?_, HeapSys.of_kept h.sys kb, h.inj.of_space kb.space,
    h.errno.of_kept kb h.inj fun w hw => ?_, ?_, ⟨h.win.1.memStore _ _, h.win.2.memStore _ _⟩,
    h.apart, h.cover, h.init, h.avail, h.rbx, h.metas, h.slots, h.rings, h.frees, h.base, h.groupsOut,
    h.pages, h.areas, h.resOld, h.bytes.trans (breakBytes pre.inv.1 h.inj kb), h.placement⟩
  · rw [List.mem_singleton] at hw; subst hw
    refine ⟨by simp only [e920]; unfold Memory.userLimit; omega, ?_⟩
    simp only [NumDisjoint, e920, t24]; omega
  · have d := h.data.of_kept kb
    refine ⟨d.budget, d.noFile, d.regionsAnon, d.foreignMapped, fun sp hs =>
      ⟨(d.brk sp hs).1, (d.brk sp hs).2.1, (d.brk sp hs).2.2.1, (d.brk sp hs).2.2.2.1,
        fun h0 h1 => sync h0 h1 sp ?_⟩⟩
    rw [hbb] at hs; exact hs
  · rw [List.mem_singleton] at hw; subst hw
    refine ⟨by simp only [e920]; unfold Memory.userLimit; omega, ?_⟩
    simp only [NumDisjoint, e920]; omega
  · obtain ⟨spz, cspz, -⟩ := h.sys.space
    have fr := h.sofar.then_kept kb h.inj h.sys.files ⟨spz, cspz⟩
      (fun w hw => by rw [List.mem_singleton] at hw; subst hw; exact w920) fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx (by unfold ctxSize; omega)⟩
    exact ⟨fr.mappings, fr.bytes, fr.files, fr.kernel⟩

set_option maxHeartbeats 4000000 in
/-- **The `brk(0)` query through the call game**, from block 34 to block 37 (taken as `h37`): the
answer is the aligned break, stored as `ctx.brk`. -/
theorem seg_brk34 {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (df : v[22] = c.call.args[22]) (r12 : word v 12 = 0) (cnt0 : Hm.ctx.availMetaAreaCount = 0)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)}
    (cur : z.current = some tid) (alone : TaskAlone z tid) {rs : List (KernelState × Decision)}
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) {B : Nat}
    (h37 : ∀ Hm' v' z' rs', AtNew c Hm' v' z' → Hm'.ctx.availMetaAreaCount = 0 → word v' 12 = 0 →
      Hm'.ctx.brk ≠ 0 → Hm'.ctx.brk ≠ BitVec.allOnes 64 → word v' 0 = 12 →
      word v' 5 = Hm'.ctx.brk + 8192 → word v' 7 = Hm'.ctx.brk + 8192 →
      z'.current = some tid → TaskAlone z' tid → (∀ r ∈ rs', SiteReply c.E c.call.mem.current r) → v'[22] = c.call.args[22] →
      CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) B (acc ++ callsObserved obs rs')
        (blk 37 Fn.__malloc_alloc_meta.b37 v' z' s)) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) (30 + (30 + B + 2))
      (acc ++ callsObserved obs rs) (blk 34 Fn.__malloc_alloc_meta.b34 v z s) := by
  have code := pre.code
  obtain ⟨sp, hsp, ok⟩ := h.sys.space
  have hz := h.data.brk sp hsp
  have z0 : (0 : BitVec 64).toNat = 0 := rfl
  -- block 34
  obtain ⟨v₄, st34, a0, a2, a7, k₄⟩ := b34_step v z s
  have p34 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st34
  have loc34 : ExpiryLocalImage image →
      ExpiryLocal image.code (blk 34 Fn.__malloc_alloc_meta.b34 v z s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 34 _ func_am rfl
  refine (CallsInvariant.steps (b := 30 + B + 2) loc34 p34 ?_).mono (by
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 34).length - 0) +
      (30 + B + 2) ≤ 30 + (30 + B + 2)
    have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 34).length - 0) ≤ 30 := by
      decide
    omega)
  apply CallsInvariant.inlineSyscall site35
    (fun raw => ∀ i (hi : i < Reg.count), Live (Fn.__malloc_alloc_meta.live 35) i → raw[i] = v₄[i])
  · intro k _
    obtain ⟨raw, step, live⟩ := b35_kernel v₄ k s
    exact ⟨raw, live, step⟩
  intro raw hraw y regs k₀ atCall
  have rr (i : Nat) (hi : i < Reg.count) (hl : Live (Fn.__malloc_alloc_meta.live 35) i) : regs[i] = v₄[i] :=
    (atCall.live i hi hl).trans (hraw i hi hl)
  have hnum : callNumber regs = LinuxUser.Syscalls.Memory.Brk.number := by
    unfold callNumber
    rw [rr 0 (by decide) (by decide)]
    change word v₄ 0 &&& 0xffffffff = _
    rw [a0]; rfl
  have harg : (callArguments regs).arg1 = 0 := by
    show regs[7].get 64 = _
    rw [rr 7 (by decide) (by decide)]
    change word v₄ 7 = _
    rw [a7, r12]
  obtain ⟨ycur, yspace, -, -, -⟩ := ProvableZdr.Llama2c.Musl.Mman.callFacts atCall.ready atCall.phase cur h.sys.ready
  refine brk_reply (cont := 36) (body := Fn.__malloc_alloc_meta.b36 place___malloc_alloc_meta) rfl
    (Image.blockAddr_of_entry entry_am 36) cur h.sys.ready hsp ok h.sys.allocated h.sys.process hz.2.2.1
    (.inr (.inr (.inl (by rw [z0]; omega)))) atCall hnum harg ?_
  intro answers value k' scope zz hR regsRet ph' shape
  have obsEq : acc ++ callsObserved obs rs ++ obs y.machine (.reply answers) =
      acc ++ callsObserved obs (rs ++ [(y.machine, .reply answers)]) := by
    simp [callsObserved, List.flatMap_append]
  rw [obsEq]
  have hrs' : ∀ r ∈ rs ++ [(y.machine, .reply answers)], SiteReply c.E c.call.mem.current r := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hrs r hr
    · rw [List.mem_singleton] at hr; subst hr; exact ⟨h.sofar.kernel.current ▸ shape,
        destructiveReply_of_made (hnum ▸ atCall.pending.madeCall) (.other (by decide) (by decide))⟩
  -- the answer: the break
  obtain ⟨task, sp', ht, hs', hcase⟩ := hR
  rw [yspace, hsp] at hs'
  cases hs'
  obtain ⟨hval, hk'⟩ := hcase.resolve_right (fun ⟨_, _, _, lt, _⟩ => by rw [z0] at lt; omega)
  subst hk'
  have aft := same_after cur h.sys h.inj atCall.ready atCall.phase ph'
  have h' := h.same aft
  -- the registers at block 36
  have sv (i : Nat) (hi : i < Reg.count) (hl : Live (Fn.__malloc_alloc_meta.live 35) i) (n0 : i ≠ 0)
      (n1 : i ≠ 1) (n11 : i ≠ 11) (n2 : i ≠ 2) (n7 : i ≠ 7) : scope[i] = v[i] :=
    ((regsRet.2 i hi n0 n1 n11).trans (rr i hi hl)).trans (k₄ i hi n0 n2 n7)
  have s0 : word scope 0 = value := congrArg (Value.get 64) regsRet.1
  have s2 : word scope 2 = 12 := by
    rw [show word scope 2 = word v₄ 2 from congrArg (Value.get 64)
      ((regsRet.2 2 (by decide) (by decide) (by decide) (by decide)).trans (rr 2 (by decide) (by decide))), a2]
  have vt : value.toNat = sp.programBreak.current := by
    rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hz.2.2.1; omega)]
  have al : brkAlign value = value := brkAlign_of_aligned (by rw [vt]; exact hz.2.2.2.1)
  -- block 36
  have w920 := (ctx_rw h'.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).2
  obtain ⟨v₆, st36, e0₆, e5₆, e7₆, k₆⟩ := b36_step scope zz.machine.external s (by rw [← code]; exact w920)
  rw [s0, al] at st36 e5₆ e7₆
  have p36 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st36
  have loc36 : ExpiryLocalImage image →
      ExpiryLocal image.code (blk 36 Fn.__malloc_alloc_meta.b36 scope zz.machine.external s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 36 _ func_am rfl
  refine (CallsInvariant.steps (b := B) loc36 p36 ?_).mono (by
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 36).length - 0) + B ≤ 30 + B
    have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 36).length - 0) ≤ 30 := by
      decide
    omega)
  have gv (i : Nat) (hi : i < Reg.count)
      (hk : i = 3 ∨ i = 4 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) : v₆[i] = v[i] := by
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (k₆ _ hi (by decide) (by decide) (by decide)).trans
        (sv _ hi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have ne0 : value ≠ 0 := fun e => by
    have := congrArg BitVec.toNat e; rw [vt, z0] at this; have := hz.1; have := hz.2.1; omega
  have ne1 : value ≠ BitVec.allOnes 64 := fun e => by
    have := congrArg BitVec.toNat e; rw [vt, BitVec.toNat_allOnes] at this; have := hz.2.2.1; omega
  have h6 := (h'.regs (gv 3 (by decide) (by decide)) (gv 4 (by decide) (by decide))
    (gv 13 (by decide) (by decide)) (gv 14 (by decide) (by decide)) (gv 15 (by decide) (by decide))
    (gv 39 (by decide) (by decide)) (gv 53 (by decide) (by decide))).setBrk pre value
    (.inr (.inr (by rw [vt]; exact hz.2.2.2.1)))
    (fun _ _ sp₂ hs₂ => by rw [aft.space, hsp] at hs₂; cases hs₂; exact vt.symm)
  have r12₆ : word v₆ 12 = 0 := by
    rw [show word v₆ 12 = word v 12 from congrArg (Value.get 64) (gv 12 (by decide) (by decide)), r12]
  obtain ⟨bb, hbb⟩ := (KeptBytes.store zz.machine.external (ctxAddr + BitVec.ofNat 64 920) value).eq
  have czz : zz.machine.external.current = some tid := aft.cm.kernel.current.trans cur
  have azz : TaskAlone zz.machine.external tid := aft.cm.kernel.taskAlone alone
  have r0₆ : word v₆ 0 = 12 := e0₆.trans s2
  have c₆ : (memStore zz.machine.external (ctxAddr + BitVec.ofNat 64 920) value).current = some tid := by
    rw [hbb]; exact czz
  have a₆ : TaskAlone (memStore zz.machine.external (ctxAddr + BitVec.ofNat 64 920) value) tid := by
    rw [hbb]; exact azz.of_tasks rfl
  exact h37 _ _ _ _ h6 cnt0 r12₆ ne0 ne1 r0₆ e5₆ e7₆ c₆ a₆ hrs'
    ((pathFlag (b := 36) (body := Fn.__malloc_alloc_meta.b36) rfl p36).trans ((show scope[22] = v[22] by apply sv <;> decide).trans df))

set_option maxHeartbeats 4000000 in
/-- **The `brk(ctx.brk + 8192)` growth through the call game**, from block 37: a growth of two
pages reaches the guard `__mmap` at block 39 (`h39`, from the state before the call and the
growth), an unchanged break stores `ctx.brk = -1` and goes on to block 27 (`h27`, path vi). -/
theorem seg_brk37 {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (df : v[22] = c.call.args[22]) (r12 : word v 12 = 0) (cnt0 : Hm.ctx.availMetaAreaCount = 0)
    (ne0 : Hm.ctx.brk ≠ 0) (ne1 : Hm.ctx.brk ≠ BitVec.allOnes 64) (e0 : word v 0 = 12)
    (e5 : word v 5 = Hm.ctx.brk + 8192) (e7 : word v 7 = Hm.ctx.brk + 8192)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)}
    (cur : z.current = some tid) (alone : TaskAlone z tid) {rs : List (KernelState × Decision)}
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) {B B' : Nat}
    (h27 : ∀ Hm' v' z' rs', AtNew c Hm' v' z' → Hm'.ctx.availMetaAreaCount = 0 → word v' 12 = 0 →
      Hm'.ctx.brk = BitVec.allOnes 64 → z'.current = some tid → TaskAlone z' tid →
      (∀ r ∈ rs', SiteReply c.E c.call.mem.current r) → v'[22] = c.call.args[22] →
      CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) B (acc ++ callsObserved obs rs')
        (blk 27 Fn.__malloc_alloc_meta.b27 v' z' s))
    (h39 : ∀ zz v' rs', AfterGrow z zz (Hm.ctx.brk.toNat / 4096) 2 (Hm.ctx.brk + 8192) →
      Hm.ctx.brk.toNat + 8192 ≤ LinuxUser.Syscalls.Memory.Range.taskSize →
      (∀ i (hi : i < Reg.count), (i = 3 ∨ i = 4 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) →
        v'[i] = v[i]) → word v' 5 = Hm.ctx.brk + 8192 →
      zz.current = some tid → TaskAlone zz tid → (∀ r ∈ rs', SiteReply c.E c.call.mem.current r) → v'[22] = c.call.args[22] →
      CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) B' (acc ++ callsObserved obs rs')
        (blk 39 Fn.__malloc_alloc_meta.b39 v' zz s)) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) (max (30 + B') (30 + B) + 2)
      (acc ++ callsObserved obs rs) (blk 37 Fn.__malloc_alloc_meta.b37 v z s) := by
  have code := pre.code
  have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  obtain ⟨sp, hsp, ok⟩ := h.sys.space
  have ms : Memory.space z = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have hz := h.data.brk sp hsp
  have hcur : sp.programBreak.current = Hm.ctx.brk.toNat := hz.2.2.2.2 ne0 ne1
  have hbk : Hm.ctx.brk.toNat % 4096 = 0 := by rw [← hcur]; exact hz.2.2.2.1
  have lt63 : Hm.ctx.brk.toNat < 2 ^ 63 := by rw [← hcur]; exact hz.2.2.1
  have e8 : (Hm.ctx.brk + 8192).toNat = Hm.ctx.brk.toNat + 8192 := by
    rw [BitVec.toNat_add]; change (Hm.ctx.brk.toNat + 8192) % 2 ^ 64 = _; omega
  apply CallsInvariant.inlineSyscall site37
    (fun raw => ∀ i (hi : i < Reg.count), Live (Fn.__malloc_alloc_meta.live 37) i → raw[i] = v[i])
  · intro k _
    obtain ⟨raw, step, live⟩ := b37_kernel v k s
    exact ⟨raw, live, step⟩
  intro raw hraw y regs k₀ atCall
  have rr (i : Nat) (hi : i < Reg.count) (hl : Live (Fn.__malloc_alloc_meta.live 37) i) : regs[i] = v[i] :=
    (atCall.live i hi hl).trans (hraw i hi hl)
  have hnum : callNumber regs = LinuxUser.Syscalls.Memory.Brk.number := by
    unfold callNumber
    rw [rr 0 (by decide) (by decide)]
    change word v 0 &&& 0xffffffff = _
    rw [e0]; rfl
  have harg : (callArguments regs).arg1 = Hm.ctx.brk + 8192 := by
    show regs[7].get 64 = _
    rw [rr 7 (by decide) (by decide)]
    exact e7
  obtain ⟨ycur, yspace, -, -, -⟩ := ProvableZdr.Llama2c.Musl.Mman.callFacts atCall.ready atCall.phase cur h.sys.ready
  refine brk_reply (cont := 38) (body := Fn.__malloc_alloc_meta.b38 place___malloc_alloc_meta) rfl
    (Image.blockAddr_of_entry entry_am 38) cur h.sys.ready hsp ok h.sys.allocated h.sys.process hz.2.2.1 ?cases
    atCall hnum harg ?tail
  case cases =>
    rw [hcur, e8]
    by_cases hle : Hm.ctx.brk.toNat + 8192 ≤ LinuxUser.Syscalls.Memory.Range.taskSize
    · have e2 : BackingStore.pageCount (Hm.ctx.brk.toNat + 8192) - BackingStore.pageCount Hm.ctx.brk.toNat = 2 := by
        unfold BackingStore.pageCount BackingStore.pageSize; omega
      refine .inl ⟨by rw [← hcur]; exact hz.2.1, by omega, hle, by
        unfold BackingStore.pageCount BackingStore.pageSize; omega, ?_⟩
      rw [e2]
      exact h.headroom pre hsp (by decide)
    · exact .inr (.inr (.inr (by omega)))
  case tail =>
    intro answers value k' scope zz hR regsRet ph' shape
    have obsEq : acc ++ callsObserved obs rs ++ obs y.machine (.reply answers) =
        acc ++ callsObserved obs (rs ++ [(y.machine, .reply answers)]) := by
      simp [callsObserved, List.flatMap_append]
    rw [obsEq]
    have hrs' : ∀ r ∈ rs ++ [(y.machine, .reply answers)], SiteReply c.E c.call.mem.current r := by
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact hrs r hr
      · rw [List.mem_singleton] at hr; subst hr; exact ⟨h.sofar.kernel.current ▸ shape,
        destructiveReply_of_made (hnum ▸ atCall.pending.madeCall) (.other (by decide) (by decide))⟩
    have sv (i : Nat) (hi : i < Reg.count) (hl : Live (Fn.__malloc_alloc_meta.live 37) i) (n0 : i ≠ 0)
        (n1 : i ≠ 1) (n11 : i ≠ 11) : scope[i] = v[i] :=
      (regsRet.2 i hi n0 n1 n11).trans (rr i hi hl)
    have s0 : word scope 0 = value := congrArg (Value.get 64) regsRet.1
    have scopeDF : scope[22] = c.call.args[22] := (show scope[22] = v[22] by apply sv <;> decide).trans df
    have s5 : word scope 5 = Hm.ctx.brk + 8192 := by
      rw [show word scope 5 = word v 5 from congrArg (Value.get 64)
        (sv 5 (by decide) (by decide) (by decide) (by decide) (by decide)), e5]
    obtain ⟨task, sp', ht, hs', hcase⟩ := id hR
    rw [yspace, hsp] at hs'
    cases hs'
    obtain ⟨v₈, st38, k₈⟩ := b38_step scope zz.machine.external s
    by_cases hv : value = Hm.ctx.brk + 8192
    · -- a growth of two pages: on to the guard
      have hle : Hm.ctx.brk.toNat + 8192 ≤ LinuxUser.Syscalls.Memory.Range.taskSize := by
        rcases hcase with ⟨e1, -⟩ | ⟨-, -, -, -, hle⟩
        · exfalso
          have := congrArg BitVec.toNat (hv.symm.trans e1)
          rw [e8, hcur, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          omega
        · rw [e8] at hle; exact hle
      have aft0 := grow_after cur h.sys h.inj atCall.ready atCall.phase hR ph' hv
        (by rw [ms, hcur, e8]; omega) (by rw [ms]; omega)
      rw [ms, hcur, e8] at aft0
      have pc1 : BackingStore.pageCount Hm.ctx.brk.toNat = Hm.ctx.brk.toNat / 4096 := by
        unfold BackingStore.pageCount BackingStore.pageSize; omega
      have pc2 : BackingStore.pageCount (Hm.ctx.brk.toNat + 8192) - Hm.ctx.brk.toNat / 4096 = 2 := by
        unfold BackingStore.pageCount BackingStore.pageSize; omega
      rw [pc1, pc2] at aft0
      rw [if_pos (s5.trans (s0.trans hv).symm)] at st38
      have p38 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st38
      have loc38 : ExpiryLocalImage image →
          ExpiryLocal image.code (blk 38 Fn.__malloc_alloc_meta.b38 scope zz.machine.external s).cursor.body :=
        fun loc => loc "__malloc_alloc_meta" _ 38 _ func_am rfl
      refine (CallsInvariant.steps (b := B') loc38 p38 ?_).mono (Nat.le_trans (by
        show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 38).length - 0) + B' ≤ 30 + B'
        have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 38).length - 0) ≤ 30 := by
          decide
        omega) (Nat.le_max_left _ _))
      have czz : zz.machine.external.current = some tid := aft0.cm.kernel.current.trans cur
      have azz : TaskAlone zz.machine.external tid := aft0.cm.kernel.taskAlone alone
      refine h39 _ _ _ aft0 hle (fun i hi hk => ?_) (by
        rw [show word v₈ 5 = word scope 5 from congrArg (Value.get 64) (k₈ 5 (by decide) (by decide)), s5])
        czz azz hrs' ((pathFlag (b := 38) (body := Fn.__malloc_alloc_meta.b38) rfl p38).trans scopeDF)
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (k₈ _ hi (by decide)).trans (sv _ hi (by decide) (by decide) (by decide) (by decide))
    · -- the break unchanged: `ctx.brk = -1`, on to block 27
      obtain ⟨-, hk'⟩ := hcase.resolve_right (fun ⟨e1, _⟩ => hv e1)
      subst hk'
      have aft := same_after cur h.sys h.inj atCall.ready atCall.phase ph'
      have h' := h.same aft
      rw [if_neg (by rw [s5, s0]; exact fun e => hv e.symm)] at st38
      have p38 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st38
      have r40 := (ctx_rw h'.mem (off := 40) (n := 8) (by unfold ctxSize; omega)).1
      have w920 := (ctx_rw h'.mem (off := 920) (n := 8) (by unfold ctxSize; omega)).2
      obtain ⟨v₆, st26, e12₆, k₆⟩ := b26_step v₈ zz.machine.external s r40 (by rw [← code]; exact w920)
      have l40 : memLoad zz.machine.external (ctxAddr + BitVec.ofNat 64 40) 64 =
          BitVec.ofNat 64 Hm.ctx.availMetaAreaCount := ctx_load h'.mem (by simp [HeapState.ctxFields])
      rw [l40, cnt0, if_pos (show BitVec.ofNat 64 0 = (0 : BitVec 64) from rfl)] at st26
      have p26 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st26
      have loc38 : ExpiryLocalImage image →
          ExpiryLocal image.code (blk 38 Fn.__malloc_alloc_meta.b38 scope zz.machine.external s).cursor.body :=
        fun loc => loc "__malloc_alloc_meta" _ 38 _ func_am rfl
      refine (CallsInvariant.steps (b := B) loc38 (p38.trans p26) ?_).mono (Nat.le_trans (by
        show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 38).length - 0) +
          max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 26).length - 0) + B ≤ 30 + B
        have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 38).length - 0) +
          max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 26).length - 0) ≤ 30 := by decide
        omega) (Nat.le_max_right _ _))
      have gv (i : Nat) (hi : i < Reg.count)
          (hk : i = 3 ∨ i = 4 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 39 ∨ i = 53) : v₆[i] = v[i] := by
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ((k₆ _ hi (by decide) (by decide)).trans (k₈ _ hi (by decide))).trans
            (sv _ hi (by decide) (by decide) (by decide) (by decide))
      have h6 := (h'.regs (gv 3 (by decide) (by decide)) (gv 4 (by decide) (by decide))
        (gv 13 (by decide) (by decide)) (gv 14 (by decide) (by decide)) (gv 15 (by decide) (by decide))
        (gv 39 (by decide) (by decide)) (gv 53 (by decide) (by decide))).setFail pre
      have r12₆ : word v₆ 12 = 0 := by rw [e12₆, l40, cnt0]; rfl
      obtain ⟨bb, hbb⟩ := (KeptBytes.store zz.machine.external (ctxAddr + BitVec.ofNat 64 920)
        (BitVec.allOnes 64)).eq
      have czz : zz.machine.external.current = some tid := aft.cm.kernel.current.trans cur
      have azz : TaskAlone zz.machine.external tid := aft.cm.kernel.taskAlone alone
      have c₆ : (memStore zz.machine.external (ctxAddr + BitVec.ofNat 64 920) (BitVec.allOnes 64)).current =
          some tid := by rw [hbb]; exact czz
      have a₆ : TaskAlone (memStore zz.machine.external (ctxAddr + BitVec.ofNat 64 920) (BitVec.allOnes 64))
          tid := by rw [hbb]; exact azz.of_tasks rfl
      exact h27 _ _ _ _ h6 cnt0 r12₆ rfl c₆ a₆ hrs'
        ((pathFlag (b := 38) (body := Fn.__malloc_alloc_meta.b38) rfl (p38.trans p26)).trans scopeDF)

end ProvableZdr.Mallocng.AM
