import ProvableZdr.Mallocng.AllocMeta.PathGuard

/-!
# `alloc_meta`'s reserve `mmap` (path vi, blocks 27–29)

With no area in the reserve and no break (`ctx.brk = -1`), block 27 maps `2 << meta_alloc_shift`
pages `PROT_NONE` anywhere. On `MAP_FAILED` (a refusal, an error, or nothing changed) block 28
returns 0 with the heap as it was (`fail28`); otherwise block 29 records the reserve after the
first page (a guard) and block 18 goes on as path (iv).
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.Basic.Space (Outside Allocated FilesApart RegionsOk)

/-- A context store of `val` at `off`, every pinned field but the one at `off` kept, the one at
`off` (if any) the new context's. -/
theorem HeapMem.ctxStore {E : HeapEnv} {H : HeapState} {m : KernelData} (hwf : HeapLayout E H)
    (hmem : HeapMem E m H) (hinj : AllInjective m) {off : Nat} (hoff : CtxWord off) (val : BitVec 64)
    (ctx' : Ctx) (hsec : ctx'.secret = H.ctx.secret)
    (hfld : ∀ f ∈ ({ H with ctx := ctx' } : HeapState).ctxFields,
      (f.addr ≠ ctxAddr + BitVec.ofNat 64 off ∧ f ∈ H.ctxFields) ∨
        f = ⟨ctxAddr + BitVec.ofNat 64 off, 8, val⟩) :
    HeapMem E (memStore m (ctxAddr + BitVec.ofNat 64 off) val) { H with ctx := ctx' } := by
  have rw₁ : Readable m ctxAddr ctxSize ∧ Writable E.code m ctxAddr ctxSize := hmem.ctxRW
  have hk : KeptBytes m (memStore m (ctxAddr + BitVec.ofNat 64 off) val) [(ctxAddr, ctxSize)] := by
    have e := ctxWord_toNat hoff
    have lo : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by
      rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega
    refine (KeptBytes.refl m _).extend (KeptBytes.store m _ _) (List.mem_singleton_self _) ?_ ?_ lo <;>
      simp only [e, ctxAddr_toNat, ctxSize] <;> unfold CtxWord ctxSize at hoff <;> omega
  refine HeapMem.withCtx hwf hmem hinj _ (.inl hsec) hk ?_
  intro f hf
  rcases hfld f hf with ⟨hne, hfH⟩ | rfl
  · have hfH' : f ∈ H.fields := by
      unfold HeapState.fields; simp only [List.mem_append, hfH, true_or, or_true]
    exact ctxStore_keeps hfH (hmem.fields f hfH') hoff hne _ hinj
  · exact ctxStore_new rw₁ hoff _

set_option maxHeartbeats 2000000 in
/-- **Block 29's stores in memory**: `meta_alloc_shift` (not pinned), `avail_meta_areas = q` and
`avail_meta_area_count = cnt`. -/
theorem HeapMem.ofRes3 {E : HeapEnv} {H : HeapState} {m : KernelData} (hwf : HeapLayout E H)
    (hmem : HeapMem E m H) (hinj : AllInjective m) (sh q : BitVec 64) (cnt : Nat) :
    HeapMem E (memStore (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48) sh)
      (ctxAddr + BitVec.ofNat 64 72) q) (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 cnt))
      { H with ctx := { H.ctx with availMetaAreas := q, availMetaAreaCount := cnt } } := by
  have w48 : CtxWord 48 := by unfold CtxWord ctxSize; omega
  have w72 : CtxWord 72 := by unfold CtxWord ctxSize; omega
  have w40 : CtxWord 40 := by unfold CtxWord ctxSize; omega
  have rw₁ : Readable m ctxAddr ctxSize ∧ Writable E.code m ctxAddr ctxSize := hmem.ctxRW
  have kb1 := KeptBytes.store m (ctxAddr + BitVec.ofNat 64 48) sh
  have kb2 := KeptBytes.store (memStore m (ctxAddr + BitVec.ofNat 64 48) sh) (ctxAddr + BitVec.ofNat 64 72) q
  have inj1 : AllInjective (memStore m (ctxAddr + BitVec.ofNat 64 48) sh) := hinj.of_space kb1.space
  have inj2 : AllInjective (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48) sh)
      (ctxAddr + BitVec.ofNat 64 72) q) := inj1.of_space kb2.space
  have rw₂ : Readable (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48) sh) (ctxAddr + BitVec.ofNat 64 72) q)
      ctxAddr ctxSize ∧ Writable E.code (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48) sh)
        (ctxAddr + BitVec.ofNat 64 72) q) ctxAddr ctxSize :=
    ⟨(rw₁.1.memStore _ _).memStore _ _, (rw₁.2.memStore _ _).memStore _ _⟩
  have rw₁' : Readable (memStore m (ctxAddr + BitVec.ofNat 64 48) sh) ctxAddr ctxSize ∧
      Writable E.code (memStore m (ctxAddr + BitVec.ofNat 64 48) sh) ctxAddr ctxSize :=
    ⟨rw₁.1.memStore _ _, rw₁.2.memStore _ _⟩
  have lo : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by
    rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega
  have hk : KeptBytes m (memStore (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48) sh)
      (ctxAddr + BitVec.ofNat 64 72) q) (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 cnt))
      [(ctxAddr, ctxSize)] := by
    have e48 := ctxWord_toNat w48
    have e72 := ctxWord_toNat w72
    have e40 := ctxWord_toNat w40
    refine (((KeptBytes.refl m _).extend kb1 (List.mem_singleton_self _) ?_ ?_ lo).extend kb2
      (List.mem_singleton_self _) ?_ ?_ lo).extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) ?_ ?_ lo <;>
      simp only [e48, e72, e40, ctxAddr_toNat, ctxSize] <;> omega
  have old (f : Field) (hf : f ∈ H.ctxFields) (h48 : f.addr ≠ ctxAddr + BitVec.ofNat 64 48)
      (h72 : f.addr ≠ ctxAddr + BitVec.ofNat 64 72) (h40 : f.addr ≠ ctxAddr + BitVec.ofNat 64 40) :
      f.Holds (memStore (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48) sh)
        (ctxAddr + BitVec.ofNat 64 72) q) (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 cnt)) := by
    have hfH : f ∈ H.fields := by
      unfold HeapState.fields; simp only [List.mem_append, hf, true_or, or_true]
    exact ctxStore_keeps hf (ctxStore_keeps hf (ctxStore_keeps hf (hmem.fields f hfH) w48 h48 _ hinj)
      w72 h72 _ inj1) w40 h40 _ inj2
  refine HeapMem.withCtx hwf hmem hinj _ (.inl rfl) hk ?_
  intro f hf
  unfold HeapState.ctxFields at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hf
  rcases hf with ((h | h | h | h | h | h | h | h) | ⟨i, hi, rfl⟩) | h <;> try subst h
  all_goals first
    | exact ctxStore_new rw₂ w40 _
    | exact ctxStore_keeps_word w72 rfl (.inl rfl) (ctxStore_new rw₁' w72 _) w40 (by decide) _ inj2
    | exact old _ (by simp [HeapState.ctxFields, HeapState.freeHead, HeapState.freeAddrs, HeapState.tail])
        (ctx_ne (by decide) (by decide) (by decide)) (ctx_ne (by decide) (by decide) (by decide))
        (ctx_ne (by decide) (by decide) (by decide))
    | exact old _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
        (ctx_ne (by omega) (by decide) (by omega)) (ctx_ne (by omega) (by decide) (by omega))
        (ctx_ne (by omega) (by decide) (by omega))

/-- **New regions keep well-formedness** when they are disjoint, low, apart from the foreign ranges,
the code, the context and the static fields, and have bytes. -/
theorem _root_.ProvableZdr.Mallocng.HeapWF.addRegions {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H)
    {N : List Region} (hdisj : (H.regions ++ N).Pairwise fun r r' => NumDisjoint r.range r'.range)
    (hlow : ∀ r ∈ N, r.base.toNat + r.len ≤ AddressSpace.userAddressLimit)
    (hforeign : ∀ r ∈ N, ∀ x ∈ E.foreign, NumDisjoint r.range x)
    (hcode : ∀ r ∈ N, ∀ b ∈ E.code, ¬ (r.base.toNat ≤ b.1.toNat ∧ b.1.toNat < r.base.toNat + r.len))
    (hctx : ∀ r ∈ N, NumDisjoint r.range (ctxAddr, ctxSize))
    (hstatic : ∀ r ∈ N, ∀ f ∈ rodataFields ++ globalFields, NumDisjoint r.range f.range)
    (hpos : ∀ r ∈ N, 0 < r.len)
    (hbase : ∀ r ∈ N, BackingStore.pageSize ≤ r.base.toNat) :
    HeapWF E { H with regions := H.regions ++ N } := by
  refine ⟨hwf.init, hwf.empty, hwf.areaAligned, fun A hA => ?_, hwf.areasNodup, hwf.issued, hwf.metasNodup,
    hwf.availCount, hwf.availMeta, hwf.metaOk, hwf.classBounds, hwf.reuseSafe, fun g hg => ?_, hwf.slotOk, hwf.slotKeys, hwf.ringClass,
    hwf.ringLinked, hwf.freeLinked, hwf.ringsNodup, hwf.ringTail, hwf.ringPartial, hwf.offRing,
    fun h => List.mem_append_left _ (hwf.reserve h), hwf.reserveAligned, hwf.brkOk, hdisj,
    fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, hwf.allocsApart, fun a ha => ?_,
    fun f hf => ?_, hwf.headerExcl, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨prov, h⟩ := hwf.areaRegion A hA; exact ⟨prov, List.mem_append_left _ h⟩
  · obtain ⟨h1, h2, h3⟩ := hwf.groupOk g hg
    refine ⟨h1, fun hm => ?_, h3⟩
    obtain ⟨⟨prov, hr⟩, rest⟩ := h2 hm
    exact ⟨⟨prov, List.mem_append_left _ hr⟩, rest⟩
  · rcases List.mem_append.1 hr with h | h
    · exact hwf.regionsLow r h
    · exact Nat.le_trans (hlow r h) (by decide)
  · rcases List.mem_append.1 hr with h | h
    · exact hwf.regionsForeign r h
    · exact hforeign r h
  · rcases List.mem_append.1 hr with h | h
    · exact hwf.regionsCode r h
    · exact hcode r h
  · rcases List.mem_append.1 hr with h | h
    · exact hwf.regionsCtx r h
    · exact hctx r h
  · obtain ⟨r, hr, hk, h1⟩ := hwf.allocsGroup a ha; exact ⟨r, List.mem_append_left _ hr, hk, h1⟩
  · obtain ⟨r, hr, hk, h1⟩ := hwf.groupZone f hf; exact ⟨r, List.mem_append_left _ hr, hk, h1⟩
  · rcases List.mem_append.1 hr with h | h
    · exact hwf.staticApart r h
    · exact hstatic r h
  · rcases List.mem_append.1 hr with h | h
    · exact hwf.regionsPos r h
    · exact hpos r h
  · exact (List.mem_append.mp hr).elim (hwf.regionsAboveZero r) (hbase r)
  · exact (List.mem_append.mp hr).elim (hwf.regionsBelowTaskSize r) (hlow r)

set_option maxHeartbeats 4000000 in
/-- **A failed reserve `mmap`**: block 28 finds `MAP_FAILED` and the epilogue returns 0, the heap as
it was at block 27. -/
theorem fail28 {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zo : KernelData} (h : AtNew c Hm v z) (e1 : Hm.ctx.brk = BitVec.allOnes 64)
    (cm : CallMem z zo (fun _ => False) (mmapWrites c))
    (space : ∃ sp, zo.currentSpace? = some sp ∧ RegionsOk sp ∧
      sp.programBreak = (Memory.space z).programBreak ∧ spaceDataPages sp ≤ spaceDataPages (Memory.space z))
    (injo : AllInjective zo) (syso : HeapSys zo) {w : Regs} (w0 : word w 0 = BitVec.allOnes 64)
    (w3 : word w 3 = 0) (w4 : word w 4 = c.call.rsp - 40)
    (w13 : word w 13 = word v 13) (w14 : word w 14 = word v 14) (w15 : word w 15 = word v 15)
    (wctl : ProvableZdr.Llama2c.savedControls w = ProvableZdr.Llama2c.savedControls v) :
    ∃ of, ExecWithin image 80 (blk 28 Fn.__malloc_alloc_meta.b28 w zo []) of ∧ AmHeapPost c of Hm := by
  have code := pre.code
  obtain ⟨spo, cspo, okspo, pbo, wpo⟩ := space
  obtain ⟨spz, cspz, -⟩ := h.sys.space
  have mso : Memory.space zo = spo := by simp only [Memory.space, cspo, Option.getD_some]
  have msz : Memory.space z = spz := by simp only [Memory.space, cspz, Option.getD_some]
  have hz := h.data.brk spz cspz
  -- the heap after the call, as it was
  obtain ⟨hm, hp, he, hf, bytes, placed⟩ := new_heap (N := []) (extra := 0) (lo := 0x419000) (hi := 0x419000) pre h
    (fun x _ hx => by omega) (fun r hr => by cases hr) (cm.mono (fun x hx => hx.elim) fun _ h => h)
    (fun x h1 h2 => by omega) (fun r hr => by cases hr) (fun r hr => by cases hr) (fun r hr => by cases hr)
    (by rw [mso]; rw [msz] at pbo wpo ⊢; simp only [List.map_nil, List.sum_nil]; omega)
  have hmH : HeapMem c.E zo Hm :=
    ⟨hm.fields, fun r hr hrw => hm.rw r (List.mem_append_left _ hr) hrw, hm.ctxRW⟩
  have dataH : HeapData c.E zo Hm := hp.toData (List.append_nil _).symm rfl rfl fun sp' hs' => by
    rw [cspo] at hs'; cases hs'
    rw [pbo, msz]
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun _ h1 => absurd e1 h1⟩
  have hfH : HeapFrameW c.H (amWrites c) c.call.mem zo Hm := hf.congr (List.append_nil _).symm
  -- the frame
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  obtain ⟨t1, ee, e1', ta, ea⟩ := tls_nums pre
  have rlow := h.frame.ret.1.1
  have stkOut : ∀ x, c.call.rsp.toNat - 24 ≤ x → x < c.call.rsp.toNat + 8 → OutsideAll (mmapWrites c) x := by
    intro x h1 h2 u hu hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> dsimp only at hin <;> (try rw [t48] at hin) <;>
      (try rw [t112] at hin) <;> omega
  have nc : ∀ {a : BitVec 64} {n : Nat}, Readable z a n → ∀ i < n, ¬ (fun _ => False) (a.toNat + i) :=
    fun _ _ _ h => h
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t16 : (c.call.rsp - BitVec.ofNat 64 16).toNat = c.call.rsp.toNat - 16 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t8 : (c.call.rsp - BitVec.ofNat 64 8).toNat = c.call.rsp.toNat - 8 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  obtain ⟨v₈, st28, k₈⟩ := b28_step w zo []
  rw [if_pos w0] at st28
  have g (i : Nat) (hi : i < Reg.count) (h19 : i ≠ 19) : v₈[i] = w[i] := k₈ i hi h19
  have fr : AmFrame c.call v₈ zo := by
    refine ⟨?_, ?_, ?_, ?_, ?_,
      ⟨cm_readable cm h.frame.rbx.1 (nc h.frame.rbx.1), ?_⟩,
      ⟨cm_readable cm h.frame.rbp.1 (nc h.frame.rbp.1), ?_⟩,
      ⟨cm_readable cm h.frame.r12.1 (nc h.frame.r12.1), ?_⟩,
      ⟨cm_readable cm h.frame.ret.1 (nc h.frame.ret.1), ?_⟩, h.frame.low⟩
    · rw [show word v₈ 4 = word w 4 from congrArg (Value.get 64) (g 4 (by decide) (by decide)), w4]
    · rw [show word v₈ 13 = word w 13 from congrArg (Value.get 64) (g 13 (by decide) (by decide)), w13,
        h.frame.r13]
    · rw [show word v₈ 14 = word w 14 from congrArg (Value.get 64) (g 14 (by decide) (by decide)), w14,
        h.frame.r14]
    · rw [show word v₈ 15 = word w 15 from congrArg (Value.get 64) (g 15 (by decide) (by decide)), w15,
        h.frame.r15]
    · refine Eq.trans ?_ (wctl.trans h.frame.ctl)
      exact ProvableZdr.Llama2c.savedControls_of_eq (congrArg (Value.get 64) (g 53 (by decide) (by decide)))
        (by rw [g 39 (by decide) (by decide)])
    · rw [cm_load cm h.frame.rbx.1.1 (nc h.frame.rbx.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 24).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 24).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.rbx.2
    · rw [cm_load cm h.frame.rbp.1.1 (nc h.frame.rbp.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 16).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 16).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.rbp.2
    · rw [cm_load cm h.frame.r12.1.1 (nc h.frame.r12.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 8).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 8).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.r12.2
    · rw [cm_load cm h.frame.ret.1.1 (nc h.frame.ret.1) (fun i hi => stkOut _ (by omega) (by
        have : i < 8 := hi; omega))]
      exact h.frame.ret.2
  obtain ⟨o, ex, ret, store, res⟩ := am_return fr
  have r0 : word o.values 0 = 0 := by
    rw [res, show word v₈ 3 = word w 3 from congrArg (Value.get 64) (g 3 (by decide) (by decide)), w3]
  refine ⟨o, (ExecWithin.step func_am (N := 12) (by decide) (by decide) st28 ex).mono (by omega),
    ⟨ret, store ▸ ⟨h.wf, hmH, dataH⟩, store ▸ injo, store ▸ he, store ▸ hfH, store ▸ syso, h.base, ?_,
      ⟨h.metas, h.slots, h.rings, h.init, h.groupsOut, fun g hg _ => h.cover g hg,
        .inl (by show Hm.frees.map _ = c.H.frees.map _; rw [h.frees]), fun hr => absurd r0 hr,
        by rw [r0]; exact fullArea_holds h.areas h.avail⟩,
      fun hr => absurd r0 hr, store ▸ bytes, h.placement,RegionCoverage.of_members h.cover⟩⟩
  have := h.pages; omega

theorem resPages_facts : ∀ k < 64,
    let x : BitVec 64 := 2 <<< k
    let L : BitVec 64 := x <<< 12
    0 < LinuxUser.Syscalls.Memory.Range.byteLength L →
      LinuxUser.Syscalls.Memory.Range.pageCount L = x.toNat ∧ 2 ≤ x.toNat ∧ L.toNat = x.toNat * 4096 := by
  decide

/-- The reserve's guard page and the reserve after it. -/
abbrev resRegs (p : BitVec 64) (n : Nat) : List Region :=
  [⟨p, 4096, .mmap, .guard⟩, ⟨p + 4096, (n - 1) * 4096, .mmap, .reserve⟩]

/-- The heap at block 18 after a new reserve at `p` of `n` pages. -/
abbrev resHeap₁ (Hm : HeapState) (p : BitVec 64) (n : Nat) : HeapState :=
  { Hm with
    regions := Hm.regions ++ resRegs p n
    ctx := { Hm.ctx with availMetaAreas := p + 4096, availMetaAreaCount := n - 1 } }

set_option maxHeartbeats 8000000 in
/-- **After a reserve `mmap` at `p` of `n` pages**: blocks 28 and 29 record the reserve after the
guard page, and block 18 has the state of path (iv). -/
theorem reserve_tail {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zo : KernelData} (h : AtNew c Hm v z) (cnt0 : Hm.ctx.availMetaAreaCount = 0)
    (e1 : Hm.ctx.brk = BitVec.allOnes 64) {p n : Nat} (hp : p % 4096 = 0) (floor : BackingStore.pageSize ≤ p) (hn : 2 ≤ n)
    (hle : p + n * 4096 ≤ LinuxUser.Syscalls.Memory.Range.taskSize)
    (un : ∀ j < n * 4096, (Memory.space z).mappingAt? (p + j) = none)
    (codeM : ∀ b ∈ image.code, ∃ mp, (Memory.space z).mappingAt? b.1.toNat = some mp)
    (cmR : CallMem z zo (fun x => ¬ Outside (p / 4096) n x) (mmapWrites c))
    (fresh : ∀ x, ¬ Outside (p / 4096) n x → ∃ mp, (Memory.space zo).mappingAt? x = some mp ∧
      (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧
      ∀ q off, Memory.location (Memory.space zo) x = some (q, off) → z.backing.nextPage ≤ q)
    (spaceR : ∃ sp, zo.currentSpace? = some sp ∧ RegionsOk sp ∧
      sp.programBreak = (Memory.space z).programBreak ∧ spaceDataPages sp ≤ spaceDataPages (Memory.space z))
    (injo : AllInjective zo) (syso : HeapSys zo) {w : Regs} (w0 : word w 0 = BitVec.ofNat 64 p)
    (w12 : word w 12 = BitVec.ofNat 64 n) (w3 : word w 3 = 0) (w4 : word w 4 = c.call.rsp - 40)
    (w13 : word w 13 = word v 13) (w14 : word w 14 = word v 14) (w15 : word w 15 = word v 15)
    (wctl : ProvableZdr.Llama2c.savedControls w = ProvableZdr.Llama2c.savedControls v)
    (s : List (Frame KernelData)) :
    ∃ k v₂, k ≤ 30 ∧ StepsN image k (blk 28 Fn.__malloc_alloc_meta.b28 w zo s)
        (blk 18 Fn.__malloc_alloc_meta.b18 v₂
          (memStore (memStore (memStore zo (ctxAddr + BitVec.ofNat 64 48)
            (memLoad zo (ctxAddr + BitVec.ofNat 64 48) 64 + 1)) (ctxAddr + BitVec.ofNat 64 72)
            (BitVec.ofNat 64 p + 4096)) (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 (n - 1))) s) ∧
      AtRes c (resHeap₁ Hm (BitVec.ofNat 64 p) n) v₂
        (memStore (memStore (memStore zo (ctxAddr + BitVec.ofNat 64 48)
          (memLoad zo (ctxAddr + BitVec.ofNat 64 48) 64 + 1)) (ctxAddr + BitVec.ofNat 64 72)
          (BitVec.ofNat 64 p + 4096)) (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 (n - 1))) := by
  have code := pre.code
  have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  have ep : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 p + 4096).toNat = p + 4096 := by
    rw [BitVec.toNat_add, ep]; change (p + 4096) % 2 ^ 64 = _; omega
  have inR : ∀ x, ¬ Outside (p / 4096) n x ↔ p ≤ x ∧ x < p + n * 4096 := by
    intro x; unfold Outside BackingStore.pageSize; constructor <;> intro hx <;> omega
  have un' : ∀ j < n * 4096, (Memory.space z).mappingAt? ((BitVec.ofNat 64 p).toNat + j) = none := by
    rw [ep]; exact un
  obtain ⟨regA, -, stA, foA, ctA, winA, tpA, errA⟩ := h.rangeApart pre (by omega) un'
  -- the new regions
  have N_in : ∀ r ∈ resRegs (BitVec.ofNat 64 p) n, p ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ p + n * 4096 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · dsimp only; rw [ep]; omega
    · dsimp only; rw [e4]
      have : (n - 1) * 4096 = n * 4096 - 4096 := by rw [Nat.sub_mul, Nat.one_mul]
      omega
  have win : ∀ r ∈ resRegs (BitVec.ofNat 64 p) n, Within r.range (BitVec.ofNat 64 p, n * 4096) := by
    intro r hr; obtain ⟨l, u⟩ := N_in r hr; exact ⟨by rw [ep]; exact l, by dsimp only [Region.range]; rw [ep]; exact u⟩
  have inN : ∀ x, ¬ Outside (p / 4096) n x → ∃ r ∈ resRegs (BitVec.ofNat 64 p) n, InRange r.range x := by
    intro x hx
    rw [inR] at hx
    by_cases h1 : x < p + 4096
    · exact ⟨_, List.mem_cons_self, by unfold InRange; dsimp only [Region.range]; rw [ep]; omega⟩
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      unfold InRange; dsimp only [Region.range]; rw [e4]
      have : (n - 1) * 4096 = n * 4096 - 4096 := by rw [Nat.sub_mul, Nat.one_mul]
      omega
  have outN : ∀ r ∈ resRegs (BitVec.ofNat 64 p) n, ∀ x, InRange r.range x → ¬ Outside (p / 4096) n x := by
    intro r hr x hin
    obtain ⟨l, u⟩ := N_in r hr
    unfold InRange at hin; dsimp only [Region.range] at hin; rw [inR]; omega
  have cmN : CallMem z zo (fun x => ∃ r ∈ resRegs (BitVec.ofNat 64 p) n, InRange r.range x) (mmapWrites c) :=
    cmR.mono (fun x hx => inN x hx) fun _ h => h
  obtain ⟨spo, cspo, okspo, pbo, wpo⟩ := spaceR
  obtain ⟨spz, cspz, -⟩ := h.sys.space
  have mso : Memory.space zo = spo := by simp only [Memory.space, cspo, Option.getD_some]
  have msz : Memory.space z = spz := by simp only [Memory.space, cspz, Option.getD_some]
  have codeOut : ∀ x ∈ c.E.code, ¬ (p ≤ x.1.toNat ∧ x.1.toNat < p + n * 4096) := by
    intro x hx ⟨h1, h2⟩
    obtain ⟨mp, hmp⟩ := codeM x (code ▸ hx)
    rw [show x.1.toNat = p + (x.1.toNat - p) by omega, un _ (by omega)] at hmp
    cases hmp
  obtain ⟨hm, hp', he, hf, bytes, placed⟩ := new_heap (extra := 0) (lo := p) (hi := p + n * 4096) pre h codeOut N_in cmN
    (fun x h1 h2 => un (x - p) (by omega) ▸ (by rw [show p + (x - p) = x by omega]))
    (fun r hr x hin => by obtain ⟨mp, hmp, hbk, hk, -⟩ := fresh x (outN r hr x hin); exact ⟨mp, hmp, hbk, hk⟩)
    (fun r hr x hin q off hl => by obtain ⟨-, -, -, -, hq⟩ := fresh x (outN r hr x hin); exact hq q off hl)
    (fun r hr hrw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> cases hrw)
    (by rw [mso]; rw [msz] at wpo ⊢; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Region.dataPages]; omega)
  -- the heap with the reserve is well formed
  have hpos : 0 < n - 1 := by omega
  have nDisj : (Hm.regions ++ resRegs (BitVec.ofNat 64 p) n).Pairwise fun r r' => NumDisjoint r.range r'.range := by
    refine List.pairwise_append.2 ⟨h.wf.regionsDisjoint, ?_, fun r hr r' hr' =>
      NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win r' hr') (regA r hr)⟩
    refine List.pairwise_pair.2 ?_
    simp only [NumDisjoint, Region.range]; rw [ep, e4]; omega
  have wf₂ := h.wf.addRegions nDisj
    (fun r hr => Nat.le_trans (N_in r hr).2 hle)
    (fun r hr x hx => NumDisjoint.within (win r hr) ⟨Nat.le_refl _, Nat.le_refl _⟩ (foA x hx))
    (fun r hr x hx ⟨h1, h2⟩ => codeOut x hx ⟨by have := (N_in r hr).1; omega, by have := (N_in r hr).2; omega⟩)
    (fun r hr => NumDisjoint.within (win r hr) ⟨Nat.le_refl _, Nat.le_refl _⟩ ctA)
    (fun r hr f hf => (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win r hr) (stA f hf)).symm)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · show 0 < 4096; decide
      · show 0 < (n - 1) * 4096; omega)
    (fun r hr => Nat.le_trans floor (N_in r hr).1)
  have al4 : (BitVec.ofNat 64 p + 4096).toNat % 4096 = 0 := by rw [e4]; omega
  have wf₁ : HeapWF c.E (resHeap₁ Hm (BitVec.ofNat 64 p) n) :=
    wf₂.withCtx _ wf₂.init wf₂.empty (fun a ha => wf₂.issued a ha) wf₂.availCount wf₂.availMeta
      (fun _ => List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => al4) wf₂.brkOk
  -- blocks 28 and 29
  obtain ⟨v₈, st28, k₈⟩ := b28_step w zo s
  have ne : ¬ word w 0 = BitVec.allOnes 64 := by
    rw [w0]; intro e
    have := congrArg BitVec.toNat e; rw [ep, BitVec.toNat_allOnes] at this; omega
  rw [if_neg ne] at st28
  have p28 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st28
  have g8 (i : Nat) (hi : i < Reg.count) (h19 : i ≠ 19) : v₈[i] = w[i] := k₈ i hi h19
  have rwc : ∀ (o : Nat), o + 8 ≤ ctxSize →
      Readable zo (ctxAddr + BitVec.ofNat 64 o) 8 ∧ Writable image.code zo (ctxAddr + BitVec.ofNat 64 o) 8 := by
    intro o ho; rw [← code]; exact ctx_rw hm ho
  obtain ⟨v₂, st29, e0₂, e5₂, k₂⟩ := b29_step v₈ zo s (rwc 48 (by decide)).2 (rwc 72 (by decide)).2
    (rwc 40 (by decide)).2
  have a0 : word v₈ 0 = BitVec.ofNat 64 p := by
    rw [show word v₈ 0 = word w 0 from congrArg (Value.get 64) (g8 0 (by decide) (by decide)), w0]
  have a12 : word v₈ 12 = BitVec.ofNat 64 n := by
    rw [show word v₈ 12 = word w 12 from congrArg (Value.get 64) (g8 12 (by decide) (by decide)), w12]
  have alc : (word v₈ 0 + 4096).setWidth 32 &&& 4095 = 0 := by
    rw [a0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, e4,
      show (4095 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have z0 : (0 : BitVec 32).toNat = 0 := rfl
    rw [z0]
    omega
  rw [if_pos alc] at st29
  have e1n : BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (2 ^ 64 - 1 + n % 2 ^ 64) % 2 ^ 64 = (n - 1) % 2 ^ 64
    omega
  simp only [res3, a0, a12, e1n] at st29
  have p29 := StepsN.of_blockStep (F := Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) func_am st29
  -- the memory at block 18
  have kb3 : KeptBytes zo (memStore (memStore (memStore zo (ctxAddr + BitVec.ofNat 64 48)
      (memLoad zo (ctxAddr + BitVec.ofNat 64 48) 64 + 1)) (ctxAddr + BitVec.ofNat 64 72)
      (BitVec.ofNat 64 p + 4096)) (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 (n - 1)))
      ([(ctxAddr + BitVec.ofNat 64 48, 64 / 8)] ++ [(ctxAddr + BitVec.ofNat 64 72, 64 / 8)] ++
        [(ctxAddr + BitVec.ofNat 64 40, 64 / 8)]) :=
    ((KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)
  obtain ⟨bb, hbb⟩ := kb3.eq
  have hm₁ := HeapMem.ofRes3 wf₂.layout hm injo (memLoad zo (ctxAddr + BitVec.ofNat 64 48) 64 + 1)
    (BitVec.ofNat 64 p + 4096) (n - 1)
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have hs24 : 24 ≤ c.call.rsp.toNat := by omega
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 := ProvableZdr.Llama2c.rsp_sub_toNat hs24
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have sa := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  have ta := (pre.scratchApart (c.tp, 8) (by simp)).1
  obtain ⟨t1, ee, e1', tap, eap⟩ := tls_nums pre
  have e48 := ctxWord_toNat (off := 48) (by unfold CtxWord ctxSize; omega)
  have e72 := ctxWord_toNat (off := 72) (by unfold CtxWord ctxSize; omega)
  have e40 := ctxWord_toNat (off := 40) (by unfold CtxWord ctxSize; omega)
  simp only [NumDisjoint, ctxAddr_toNat, ctxSize, tb, amDepth] at sa ta
  have kbW : ∀ w' ∈ [(ctxAddr + BitVec.ofNat 64 48, 64 / 8)] ++ [(ctxAddr + BitVec.ofNat 64 72, 64 / 8)] ++
      [(ctxAddr + BitVec.ofNat 64 40, 64 / 8)], w'.1.toNat + w'.2 ≤ Memory.userLimit ∧
        NumDisjoint (c.call.rsp - BitVec.ofNat 64 24, 32) w' ∧ NumDisjoint (c.tp, 8) w' := by
    intro w' hw'
    simp only [List.mem_append, List.mem_singleton] at hw'
    rcases hw' with (rfl | rfl) | rfl <;>
      refine ⟨by simp only [e48, e72, e40]; unfold Memory.userLimit; omega, ?_, ?_⟩ <;>
      simp only [NumDisjoint, e48, e72, e40, t24] <;> omega
  -- the frame
  have rlow := h.frame.ret.1.1
  have stkOut : ∀ x, c.call.rsp.toNat - 24 ≤ x → x < c.call.rsp.toNat + 8 → OutsideAll (mmapWrites c) x := by
    intro x h1 h2 u hu hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> dsimp only at hin <;> (try rw [t48] at hin) <;>
      (try rw [t112] at hin) <;> omega
  have off : ∀ x, (Memory.space z).mappingAt? x ≠ none → Outside (p / 4096) n x := by
    intro x hx
    refine Classical.byContradiction fun hc => hx ?_
    rw [inR] at hc
    rw [show x = p + (x - p) by omega]; exact un _ (by omega)
  have offR : ∀ {a : BitVec 64} {k : Nat}, Readable z a k →
      ∀ i < k, ¬ (fun x => ¬ Outside (p / 4096) n x) (a.toNat + i) :=
    fun hr i hi hn => hn (off _ (mapped_of_readable hr i hi))
  have offCode : ∀ x ∈ c.E.code, ¬ (fun x => ¬ Outside (p / 4096) n x) x.1.toNat := by
    intro x hx hn
    rw [inR] at hn
    exact codeOut x hx hn
  have g2 (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h5 : i ≠ 5) (h19 : i ≠ 19) : v₂[i] = w[i] :=
    (k₂ i hi h0 h5 h19).trans (g8 i hi h19)
  have fzo : AmFrame c.call v₂ zo := by
    refine ⟨?_, ?_, ?_, ?_, ?_,
      ⟨cm_readable cmR h.frame.rbx.1 (offR h.frame.rbx.1), ?_⟩,
      ⟨cm_readable cmR h.frame.rbp.1 (offR h.frame.rbp.1), ?_⟩,
      ⟨cm_readable cmR h.frame.r12.1 (offR h.frame.r12.1), ?_⟩,
      ⟨cm_readable cmR h.frame.ret.1 (offR h.frame.ret.1), ?_⟩, h.frame.low⟩
    · rw [show word v₂ 4 = word w 4 from congrArg (Value.get 64) (g2 4 (by decide) (by decide) (by decide)
        (by decide)), w4]
    · rw [show word v₂ 13 = word w 13 from congrArg (Value.get 64) (g2 13 (by decide) (by decide) (by decide)
        (by decide)), w13, h.frame.r13]
    · rw [show word v₂ 14 = word w 14 from congrArg (Value.get 64) (g2 14 (by decide) (by decide) (by decide)
        (by decide)), w14, h.frame.r14]
    · rw [show word v₂ 15 = word w 15 from congrArg (Value.get 64) (g2 15 (by decide) (by decide) (by decide)
        (by decide)), w15, h.frame.r15]
    · refine Eq.trans ?_ (wctl.trans h.frame.ctl)
      exact ProvableZdr.Llama2c.savedControls_of_eq (congrArg (Value.get 64) (g2 53 (by decide) (by decide) (by decide)
        (by decide))) (by rw [g2 39 (by decide) (by decide) (by decide) (by decide)])
    · rw [cm_load cmR h.frame.rbx.1.1 (offR h.frame.rbx.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 24).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 24).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.rbx.2
    · have t16 : (c.call.rsp - BitVec.ofNat 64 16).toNat = c.call.rsp.toNat - 16 :=
        ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
      rw [cm_load cmR h.frame.rbp.1.1 (offR h.frame.rbp.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 16).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 16).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.rbp.2
    · have t8 : (c.call.rsp - BitVec.ofNat 64 8).toNat = c.call.rsp.toNat - 8 :=
        ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
      rw [cm_load cmR h.frame.r12.1.1 (offR h.frame.r12.1) (fun i hi => stkOut _ (by
        change c.call.rsp.toNat - 24 ≤ (c.call.rsp - BitVec.ofNat 64 8).toNat + i; omega) (by
        change (c.call.rsp - BitVec.ofNat 64 8).toNat + i < _; have : i < 8 := hi; omega))]
      exact h.frame.r12.2
    · rw [cm_load cmR h.frame.ret.1.1 (offR h.frame.ret.1) (fun i hi => stkOut _ (by omega) (by
        have : i < 8 := hi; omega))]
      exact h.frame.ret.2
  have fr₁ := fzo.kept kb3 injo hs24 fun w' hw' => ⟨(kbW w' hw').1, (kbW w' hw').2.1⟩
  -- the stack window
  have winZ : Readable zo (amScratchBase c) amDepth ∧ Writable c.E.code zo (amScratchBase c) amDepth :=
    ⟨cm_readable cmR h.win.1 (offR h.win.1), writable_through cmR h.win.2 (offR h.win.1) offCode⟩
  have wr : ∀ w' ∈ [(ctxAddr + BitVec.ofNat 64 48, 64 / 8)] ++ [(ctxAddr + BitVec.ofNat 64 72, 64 / 8)] ++
      [(ctxAddr + BitVec.ofNat 64 40, 64 / 8)], Writable c.E.code zo w'.1 w'.2 := by
    intro w' hw'
    simp only [List.mem_append, List.mem_singleton] at hw'
    rcases hw' with (rfl | rfl) | rfl
    · exact (ctx_rw hm (off := 48) (n := 8) (by unfold ctxSize; omega)).2
    · exact (ctx_rw hm (off := 72) (n := 8) (by unfold ctxSize; omega)).2
    · exact (ctx_rw hm (off := 40) (n := 8) (by unfold ctxSize; omega)).2
  have csz₉ : (memStore (memStore (memStore zo (ctxAddr + BitVec.ofNat 64 48)
      (memLoad zo (ctxAddr + BitVec.ofNat 64 48) 64 + 1)) (ctxAddr + BitVec.ofNat 64 72)
      (BitVec.ofNat 64 p + 4096)) (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 (n - 1))).currentSpace? =
      some spo := by rw [hbb]; exact cspo
  have hz := h.data.brk spz cspz
  refine ⟨_, v₂, ?gbound, p28.trans p29, ⟨fr₁, wf₁, hm₁, ?gdata, HeapSys.of_kept syso kb3,
    injo.of_space kb3.space, he.of_kept kb3 injo fun w' hw' => ⟨(kbW w' hw').1, (kbW w' hw').2.2⟩, ?gsofar,
    ⟨kb3.readable winZ.1, kb3.writable winZ.2⟩, ?gapart, fun r hr => List.mem_append_left _ (h.cover r hr),
    h.init, h.avail, hpos, ?gr5, ?grbx, h.metas, h.slots, h.rings, h.frees, h.base, ?ggout, ?gpages, h.areas,
    ?gres, bytes.trans (ctxBytes pre.inv.1 injo kb3 (fun w hw => by
      simp only [List.mem_append,List.mem_singleton] at hw
      rcases hw with (rfl|rfl)|rfl <;> exact within_ctx (by decide))), placed⟩⟩
  case gbound =>
    show max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 28).length - 0) +
      max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 29).length - 0) ≤ 30
    decide
  case gdata =>
    exact (hp'.of_kept kb3).toData (by simp only [resHeap₁]) (by simp only [resHeap₁])
      (by simp only [resHeap₁, Nat.add_zero])
      fun sp' hs' => by
        rw [csz₉] at hs'; cases hs'
        rw [pbo, msz]
        exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun _ h1 => absurd e1 h1⟩
  case gsofar =>
    exact (hf.then_kept kb3 injo syso.files ⟨spo, cspo⟩ wr fun w' hw' => by
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with (rfl | rfl) | rfl <;>
        exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx (by unfold ctxSize; omega)⟩).congr
      (by simp only [resHeap₁])
  case gapart =>
    intro w' hw' r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.apart w' hw' r hr'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact NumDisjoint.within (win r hr') ⟨Nat.le_refl _, Nat.le_refl _⟩ tpA.symm
      · exact NumDisjoint.within (win r hr') ⟨Nat.le_refl _, Nat.le_refl _⟩ errA.symm
      · exact NumDisjoint.within (win r hr') ⟨Nat.le_refl _, Nat.le_refl _⟩ winA
  case gr5 =>
    show word v₂ 5 = BitVec.ofNat 64 p + 4096
    rw [e5₂, a0]
  case grbx =>
    rw [show word v₂ 3 = word w 3 from congrArg (Value.get 64) (g2 3 (by decide) (by decide) (by decide)
      (by decide)), w3]
  case ggout =>
    intro g hg hk
    rcases List.mem_append.1 hg with hg' | hg'
    · exact h.groupsOut g hg' hk
    · obtain ⟨o', ho⟩ := hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl <;> cases ho
  case gpages =>
    have := h.pages
    show ((Hm.regions ++ resRegs (BitVec.ofNat 64 p) n).map Region.dataPages).sum + Hm.spent ≤ c.H.dataPages
    unfold HeapState.dataPages at this ⊢
    rw [List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Region.dataPages]
    omega
  case gres =>
    intro r hr hk
    rcases List.mem_append.1 hr with hr' | hr'
    · exact .inl (h.resOld r hr' hk)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · cases hk
      · exact .inr rfl

/-- No effect: a `PageEffect` on no page. -/
theorem effect_none {s : KernelData} {sp : AddressSpace} (hsp : s.currentSpace? = some sp) (ok : RegionsOk sp)
    (alloc : Allocated s) (inj : AllInjective s) (files : FilesApart s) (P : Nat) : PageEffect s s P 0 := by
  have msp : Memory.space s = sp := by simp only [Memory.space, hsp, Option.getD_some]
  exact ⟨CallMem.refl ⟨sp, hsp⟩ _ _, ⟨sp, hsp, ok, by rw [msp], by rw [msp]; exact Nat.le_refl _⟩, alloc, inj, files⟩

/-- The reserve call's registers make the reserve's arguments. -/
theorem res_args {u : Regs} {L : BitVec 64} (u1 : word u 1 = 34) (u2 : word u 2 = 0) (u6 : word u 6 = L)
    (u7 : word u 7 = 0) (u8 : word u 8 = 4294967295) (u9 : word u 9 = 0) :
    ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = resArgs L := by
  simp only [ProvableZdr.Llama2c.Musl.Mman.mmapArgs, u1, u2, u6, u7, u8, u9, resArgs]
  rfl

/-- What the reserve `mmap` does, for `mmap_wrapper`. -/
abbrev ResOutcome (z : KernelData) (L : BitVec 64) (P C : Nat) (value : BitVec 64) (k' : KernelData) : Prop :=
  (C = 0 ∧ Musl.ErrorResult value) ∨
  (∃ p, value = BitVec.ofNat 64 p ∧ P = p / 4096 ∧ C = LinuxUser.Syscalls.Memory.Range.pageCount L ∧
    p % 4096 = 0 ∧ BackingStore.pageSize ≤ p ∧ 0 < LinuxUser.Syscalls.Memory.Range.byteLength L ∧
    p + LinuxUser.Syscalls.Memory.Range.byteLength L ≤ LinuxUser.Syscalls.Memory.Range.taskSize ∧
    (∀ j < LinuxUser.Syscalls.Memory.Range.pageCount L * 4096, (Memory.space z).mappingAt? (p + j) = none) ∧
    (∀ x, ¬ Outside (p / 4096) (LinuxUser.Syscalls.Memory.Range.pageCount L) x → ∃ mp,
      (Memory.space k').mappingAt? x = some mp ∧ (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧
      ∀ q off, Memory.location (Memory.space k') x = some (q, off) → z.backing.nextPage ≤ q) ∧
    (∀ b ∈ image.code, ∃ mp, (Memory.space z).mappingAt? b.1.toNat = some mp))

set_option maxHeartbeats 2000000 in
/-- **What the reserve `mmap` does**, for `mmap_wrapper`: nothing (an error), or fresh pages where the
range was unmapped. -/
theorem reserve_heff {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) {u : Regs} {L : BitVec 64}
    (ma : ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = resArgs L) :
    ∀ s raw value k', Allocated s → AllInjective s → FilesApart s →
      (∃ sp, s.currentSpace? = some sp ∧ RegionsOk sp) → s.backing.nextPage = z.backing.nextPage →
      Memory.space s = Memory.space z → s.fileSystem = z.fileSystem →
      (∀ b ∈ image.code, ∃ mp, (Memory.space z).mappingAt? b.1.toNat = some mp) →
      ProvableZdr.Llama2c.Musl.Mman.MmapRaw u raw → ProvableZdr.Llama2c.Musl.Mman.MmapOutcome s raw value k' →
      ∃ P C, PageEffect s k' P C ∧ ResOutcome z L P C value k' ∧
        (∀ w ∈ mmapWrites c, ∀ i < w.2, Outside P C (w.1.toNat + i)) ∧
        (∀ x ∈ image.code, Outside P C x.1.toNat) := by
  intro s raw value k' alloc inj files ⟨sp₀, hsp₀, ok₀⟩ np ms fs codeM rawOk outc
  obtain ⟨task, sp, ct, cs, choice, hv, hk⟩ := outc
  rw [hsp₀] at cs; cases cs
  have found : s.space? task.space = some sp₀ := by
    unfold KernelData.currentSpace? at hsp₀; rw [ct] at hsp₀; exact hsp₀
  generalize hd : Syscalls.Memory.Mmap.Arguments.decode raw = a at choice hk hv
  have ha : a = resArgs L := hd.symm.trans (rawOk.trans ma)
  subst ha; subst hk; subst hv
  have msp : Memory.space s = sp₀ := by simp only [Memory.space, hsp₀, Option.getD_some]
  rcases reserve_effect ct found ok₀ alloc inj files L choice with ⟨hk0, herr⟩ | ⟨p, hval, hp, floor, hpos, hle, hun, eff, fresh⟩
  · rw [hk0]
    refine ⟨0, 0, effect_none hsp₀ ok₀ alloc inj files 0, .inl ⟨rfl, herr⟩, fun w _ i _ => ?_, fun x _ => ?_⟩ <;>
      (unfold Outside; omega)
  · -- the range was unmapped, so it misses every mapped byte
    have unz : ∀ j < LinuxUser.Syscalls.Memory.Range.pageCount L * 4096,
        (Memory.space z).mappingAt? (p + j) = none := by
      intro j hj
      rw [← ms, msp]
      cases hm : sp₀.mappingAt? (p + j) with
      | none => rfl
      | some mp =>
        exfalso
        have := ProvableZdr.Llama2c.Musl.Mman.outside_of_unmapped hun hm
        unfold Outside BackingStore.pageSize at this; omega
    have offMapped : ∀ x, (Memory.space z).mappingAt? x ≠ none →
        Outside (p / 4096) (LinuxUser.Syscalls.Memory.Range.pageCount L) x := by
      intro x hx
      refine Classical.byContradiction fun hc => hx ?_
      unfold Outside BackingStore.pageSize at hc
      rw [show x = p + (x - p) by omega]; exact unz _ (by omega)
    have hs0 := pre.stack.1
    unfold amDepth at hs0
    have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs0
    have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
      ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
    have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
      ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
    refine ⟨_, _, eff, .inr ⟨p, hval, rfl, rfl, hp, floor, hpos, hle, unz,
      fun x hx => by obtain ⟨mp, hmp, hbk, hk, hq⟩ := fresh x hx; exact ⟨mp, hmp, hbk, hk, fun q off hl => np ▸ hq q off hl⟩,
      codeM⟩, fun w hw i hi => ?_, fun x hx => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · refine offMapped _ (mapped_of_readable h.win.1 (256 - 48 + i) (by unfold amDepth; dsimp only at hi; omega) |>
          fun hm => by rwa [tb, show c.call.rsp.toNat - 256 + (256 - 48 + i) = (c.call.rsp - BitVec.ofNat 64 48).toNat + i by
            dsimp only at hi; rw [t48]; omega] at hm)
      · refine offMapped _ (mapped_of_readable h.win.1 (256 - 112 + i) (by unfold amDepth; dsimp only at hi; omega) |>
          fun hm => by rwa [tb, show c.call.rsp.toNat - 256 + (256 - 112 + i) = (c.call.rsp - BitVec.ofNat 64 112).toNat + i by
            dsimp only at hi; rw [t112]; omega] at hm)
      · exact offMapped _ (mapped_of_readable h.errno.2.2.1 i hi)
    · obtain ⟨mp, hmp⟩ := codeM x hx
      exact offMapped _ (by rw [hmp]; exact Option.some_ne_none _)

set_option maxHeartbeats 4000000 in
/-- **What a refused reserve `mmap` leaves**: the return address, `__mmap`'s frame and `errno`
written, -1. -/
theorem refused_after {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) {u : Regs} {retPc : BitVec 64}
    (u4 : word u 4 = c.call.rsp - BitVec.ofNat 64 48) (u53 : word u 53 = c.tp)
    {o : CFG.Output Value KernelData Reg.count}
    (ref : ProvableZdr.Llama2c.Musl.Mman.MmapRefused ⟨u, memStore z (c.call.rsp - BitVec.ofNat 64 48) retPc⟩ o) :
    CallMem z o.store (fun _ => False) (mmapWrites c) ∧
    (∃ sp, o.store.currentSpace? = some sp ∧ RegionsOk sp ∧
      sp.programBreak = (Memory.space z).programBreak ∧ spaceDataPages sp ≤ spaceDataPages (Memory.space z)) ∧
    AllInjective o.store ∧ HeapSys o.store ∧ word o.values 0 = -1 ∧
    Call.Returns ⟨u, memStore z (c.call.rsp - BitVec.ofNat 64 48) retPc⟩ o := by
  obtain ⟨-, ret, rax, -, W, inW, stored⟩ := ref
  have code := pre.code
  have hs0 := pre.stack.1
  unfold amDepth at hs0
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  generalize hz₀ : memStore z (c.call.rsp - BitVec.ofNat 64 48) retPc = z₀ at *
  have kb : KeptBytes z z₀ [(c.call.rsp - BitVec.ofNat 64 48, 8)] := hz₀ ▸ KeptBytes.store z _ _
  obtain ⟨b₀, hb₀⟩ := kb.eq
  obtain ⟨sp, hsp, ok⟩ := h.sys.space
  have msz : Memory.space z = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have hsp₀ : z₀.currentSpace? = some sp := by rw [hb₀]; exact hsp
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  have w112 := win st (k := 112) (n := 64) (by decide) (by decide)
  have inj₀ : AllInjective z₀ := h.inj.of_space kb.space
  have sys₀ : HeapSys z₀ := HeapSys.of_kept h.sys kb
  have ld_tp : memLoad z₀ c.tp 64 = c.tp := by
    rw [kb.load_disj h.inj (by omega) (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      refine ⟨w48.1.1, ?_⟩
      simp only [NumDisjoint]; rw [t48]; omega)]
    exact h.errno.2.1
  have slot : Musl.errnoSlotOf u z₀ = errnoAddr c.tp := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    change memLoad z₀ (word u 53) 64 + 0x34 = _
    rw [u53, ld_tp]; rfl
  have e112 : word u 4 - BitVec.ofNat 64 64 = c.call.rsp - BitVec.ofNat 64 112 := by
    rw [u4, BitVec.sub_sub]; rfl
  have fr : Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth = (c.call.rsp - BitVec.ofNat 64 112, 64) := by
    unfold Musl.wrapperFrame ProvableZdr.Llama2c.Musl.Mman.mmapDepth; exact Prod.ext e112 rfl
  have wrW : ∀ w ∈ W, Writable c.E.code z₀ w.1 w.2 := by
    intro w hw
    obtain ⟨a, ha, h1, h2⟩ := inW w hw
    change a ∈ [Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth, (Musl.errnoSlotOf u z₀, 4)] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [fr] at h1 h2; exact (kb.writable w112.2).sub h1 h2
    · rw [slot] at h1 h2; exact (kb.writable h.errno.2.2.2).sub h1 h2
  have cmA := CallMem.of_kept (code := c.E.code) kb h.inj h.sys.files ⟨sp, hsp⟩ (fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact w48.2) (fun _ => False)
  have cmB := CallMem.of_stored stored inj₀ sys₀.files ⟨sp, hsp₀⟩ wrW (fun _ => False)
  have cm : CallMem z o.store (fun _ => False) (mmapWrites c) := by
    refine (cmA.trans cmB).mono (fun x hx => by simp at hx) ?_
    intro x hx w hw hin
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | hw
    · exact hx _ (by simp) hin
    · obtain ⟨a, ha, h1, h2⟩ := inW w hw
      change a ∈ [Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth, (Musl.errnoSlotOf u z₀, 4)] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [fr] at h1 h2
        exact hx (c.call.rsp - BitVec.ofNat 64 112, 64) (by simp) ⟨by dsimp only at h1 ⊢; omega,
          by dsimp only at h2 ⊢; omega⟩
      · rw [slot] at h1 h2
        exact hx (errnoAddr c.tp, 4) (by simp) ⟨by dsimp only at h1 ⊢; omega, by dsimp only at h2 ⊢; omega⟩
  obtain ⟨k, kb₂, times⟩ := stored
  have m₃ := TimersExpired.memory times
  obtain ⟨b₂, hb₂⟩ := kb₂.eq
  have cso : o.store.currentSpace? = some sp := by rw [m₃.1, hb₂]; exact hsp₀
  have mso : Memory.space o.store = Memory.space z := by
    rw [msz]; simp only [Memory.space, cso, Option.getD_some]
  have injo : AllInjective o.store := h.inj.of_space mso
  have fso : o.store.fileSystem = z.fileSystem := cm.files.1
  have npo : o.store.backing.nextPage = z.backing.nextPage := by
    rw [m₃.2.1, kb₂.nextPage, kb.nextPage]
  refine ⟨cm, ⟨sp, cso, ok, by rw [msz], by rw [msz]; exact Nat.le_refl _⟩, injo,
    ⟨Musl.CallsReady.of_kernelKept h.sys.ready cm.kernel, ⟨sp, cso, ok⟩,
      allocated_of_view h.sys.allocated (fun x => by rw [mso]) npo fso,
      fun x mp q hm hw hb => by rw [fso]; rw [mso] at hm; exact h.sys.files x mp q hm hw hb,
      cm.kernel.currentProcess ▸ h.sys.process⟩, rax, ret⟩

/-- The budget of path (iv) from block 18. -/
noncomputable abbrev resBudget : Nat :=
  30 + (1 + callsBudget image "__mprotect" ProvableZdr.Llama2c.Musl.Mman.mprotectDFSpec 0 + 1 + 80)

set_option maxHeartbeats 8000000 in
/-- **Path (vi), the reserve `mmap`, through the call game**, from block 27: a refusal or a failure
returns 0 (`fail28`); fresh pages make the reserve (`reserve_tail`) and path (iv) follows (`seg_res`). -/
theorem seg_mmap {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (df : v[22] = c.call.args[22]) (cnt0 : Hm.ctx.availMetaAreaCount = 0)
    (e1 : Hm.ctx.brk = BitVec.allOnes 64)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)}
    (cur : z.current = some tid) (alone : TaskAlone z tid) {rs : List (KernelState × Decision)}
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc)
      (30 + (1 + callsBudget image "__mmap" ProvableZdr.Llama2c.Musl.Mman.mmapDFSpec 0 + 1 + max 80 (30 + resBudget)))
      (acc ++ callsObserved obs rs) (blk 27 Fn.__malloc_alloc_meta.b27 v z s) := by
  have code := pre.code
  obtain ⟨spz, cspz, okz⟩ := h.sys.space
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  have w112 := win st (k := 112) (n := 64) (by decide) (by decide)
  have r48c := (ctx_rw h.mem (off := 48) (n := 8) (by unfold ctxSize; omega)).1
  have rsp' : word v 4 - 8 = c.call.rsp - BitVec.ofNat 64 48 := by
    rw [h.frame.rsp, BitVec.sub_sub]; rfl
  obtain ⟨u, st27, u1, u2, u4, u6, u7, u8, u9, u12, keep⟩ :=
    b27_call v z s r48c (by rw [rsp', ← code]; exact w48.2)
  have g (i : Nat) (hi : i < Reg.count) (h1 : i ≠ 1) (h2 : i ≠ 2) (h4 : i ≠ 4) (h6 : i ≠ 6) (h7 : i ≠ 7)
      (h8 : i ≠ 8) (h9 : i ≠ 9) (h12 : i ≠ 12) : u[i] = v[i] := keep i hi h1 h2 h4 h6 h7 h8 h9 h12
  have gw (i : Nat) (hi : i < Reg.count) (h1 : i ≠ 1) (h2 : i ≠ 2) (h4 : i ≠ 4) (h6 : i ≠ 6) (h7 : i ≠ 7)
      (h8 : i ≠ 8) (h9 : i ≠ 9) (h12 : i ≠ 12) : word u i hi = word v i hi :=
    congrArg (Value.get 64) (g i hi h1 h2 h4 h6 h7 h8 h9 h12)
  have tp53 : word u 53 = c.tp := by
    have := congrArg Prod.fst h.frame.ctl
    exact (gw 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (this.trans pre.fs)
  have uctl : ProvableZdr.Llama2c.savedControls u = ProvableZdr.Llama2c.savedControls v :=
    ProvableZdr.Llama2c.savedControls_of_eq (gw 53 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
      (by rw [g 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)])
  have ma := res_args u1 u2 u6 u7 u8 u9
  have entered : Thread.enterFn image "__mmap" u (memStore z (word v 4 - 8) (0x406ba8 : BitVec 64))
      (.call "__malloc_alloc_meta" 28 (some ⟨64, 0x406ba8⟩) :: s) =
      some (ProvableZdr.Llama2c.Musl.Mman.mBlock 0 Fn.__mmap.b0 u (memStore z (word v 4 - 8) (0x406ba8 : BitVec 64))
        (.call "__malloc_alloc_meta" 28 (some ⟨64, 0x406ba8⟩) :: s)) := by
    rw [Thread.enterFn_of_func ProvableZdr.Llama2c.Musl.Mman.func___mmap]; rfl
  obtain ⟨n, t₁, path, hn, step, hfn, hst, -⟩ := steps_to_last (t := blk 27 Fn.__malloc_alloc_meta.b27 v z s)
    func_am (by rw [st27, entered]; simp)
  have hn' : n < 30 := by
    have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 27).length - 0) ≤ 30 := by
      decide
    exact Nat.lt_of_lt_of_le hn this
  have loc27 : ExpiryLocalImage image →
      ExpiryLocal image.code (blk 27 Fn.__malloc_alloc_meta.b27 v z s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 27 _ func_am rfl
  refine (CallsInvariant.steps (b := 1 + callsBudget image "__mmap" ProvableZdr.Llama2c.Musl.Mman.mmapDFSpec 0 + 1 +
    max 80 (30 + resBudget)) loc27 path ?_).mono (by omega)
  have kb : KeptBytes z (memStore z (word v 4 - 8) (0x406ba8 : BitVec 64)) [(word v 4 - 8, 8)] :=
    KeptBytes.store z _ _
  obtain ⟨bb, hbb⟩ := kb.eq
  have cur₀ : (memStore z (word v 4 - 8) (0x406ba8 : BitVec 64)).current = some tid := by rw [hbb]; exact cur
  have alone₀ : TaskAlone (memStore z (word v 4 - 8) (0x406ba8 : BitVec 64)) tid := by
    rw [hbb]; exact alone.of_tasks rfl
  have u4' : word u 4 = c.call.rsp - BitVec.ofNat 64 48 := u4.trans rsp'
  have entry := mmap_entry (retPc := (0x406ba8 : BitVec 64)) pre h.inj h.sys.ready w112 w48 h.errno u4' tp53
    (by decide)
  rw [← rsp'] at entry
  apply SatisfiesCalls.call_cont ProvableZdr.Llama2c.Musl.Mman.mmap_df_satisfies
    (c := (⟨u, memStore z (word v 4 - 8) (0x406ba8 : BitVec 64)⟩ : Call)) (Nat.zero_le _) ?pre cur₀ alone₀
    (fun hi => (stepsN_expiredKernel hi (loc27 hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (by rw [step, st27, hfn, hst])
  case pre =>
    refine ⟨⟨rfl, rfl⟩, entry, ⟨spz, by rw [hbb]; exact cspz⟩, fun sp hsp => ?_,
      fun x p off hl => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbb] at hsp; change z.currentSpace? = some sp at hsp; rw [cspz] at hsp; cases hsp; exact okz
    · rw [hbb] at hl; exact (HeapSys.of_kept h.sys kb).allocated.mapped x p off (by rw [hbb]; exact hl)
    · rw [ma]; exact .inl rfl
    · rw [u9]; decide
    all_goals intro h32; rw [ma] at h32; exact absurd (show (0x22 : BitVec 64) = 0x32 from h32) (by decide)
  · rintro o rs' ⟨post, wrapperDF⟩
    have pushDF : u[22] = v[22] := by apply g <;> decide
    have outDF : o.values[22] = c.call.args[22] := wrapperDF.trans (pushDF.trans df)
    rw [rsp'] at post
    have tailOf : ∀ of, ExecWithin image 80 (blk 28 Fn.__malloc_alloc_meta.b28 o.values o.store []) of →
        AmHeapPost c of Hm → (∀ r ∈ rs', SiteReply c.E c.call.mem.current r) → o.tag = some ⟨64, (0x406ba8 : BitVec 64)⟩ →
        ∃ v', Thread.ret image (.call "__malloc_alloc_meta" 28 (some ⟨64, 0x406ba8⟩) :: s) o = .next v' ∧
          CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc) (max 80 (30 + resBudget))
            (acc ++ callsObserved obs rs ++ callsObserved obs rs') v' := by
      intro of ex apost shp tag
      refine ⟨_, ret_call_next image "__malloc_alloc_meta" 28 _ s o _
        (Fn.__malloc_alloc_meta.b28 place___malloc_alloc_meta) (by rw [tag]; simp [Frame.accepts]) func_am rfl, ?_⟩
      have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := amSiteSpec) (c := c) (s := s) (acc := acc) (rs := rs ++ rs')
        (L := L) (tid := tid) (obs := obs) (t := blk 28 Fn.__malloc_alloc_meta.b28 o.values o.store []) ex rfl
        (fun loc => loc "__malloc_alloc_meta" _ 28 _ func_am rfl)
        ⟨fun r hr => (List.mem_append.1 hr).elim (hrs r) (shp r), _, apost,
        (congrArg (Value.get 1) ((returnFlag (b := 28) (body := Fn.__malloc_alloc_meta.b28) rfl ex).trans outDF)).trans pre.df⟩ (amPost_kept c (rs ++ rs'))
      rw [callsObserved_append, ← List.append_assoc] at seg
      exact seg.mono (Nat.le_max_left _ _)
    rw [hfn, hst]
    by_cases hrf : rs' = [] ∧ ProvableZdr.Llama2c.Musl.Mman.MmapRefused
      ⟨u, memStore z (c.call.rsp - BitVec.ofNat 64 48) (0x406ba8 : BitVec 64)⟩ o
    · obtain ⟨hrs'', ref⟩ := hrf
      obtain ⟨cm, space, injo, syso, rax, ret⟩ := refused_after pre h u4' tp53 ref
      have ck := ret.2.2
      obtain ⟨of, ex, apost⟩ := fail28 pre h e1 cm space injo syso rax
        (ck.1.trans ((gw 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans h.rbx))
        (by rw [ret.2.1]; change word u 4 + 8 = _; rw [u4']; exact sub48_add8 _)
        (ck.2.2.2.1.trans (gw 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (ck.2.2.2.2.1.trans (gw 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (ck.2.2.2.2.2.1.trans (gw 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (ck.2.2.2.2.2.2.trans uctl)
      exact tailOf of ex apost (by rw [hrs'']; intro r hr; cases hr) (by
        rw [ret.1]; congr 2
        change memLoad (memStore z (c.call.rsp - BitVec.ofNat 64 48) (0x406ba8 : BitVec 64))
          (word u 4) 64 = _
        rw [u4', memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (by rw [← code]; exact w48.2)])
    · obtain ⟨_, P, C, value, k', hR, rax, spo, cmG, spaceG, -, injo, syso, tag, regs, ck⟩ :=
        mmap_wrapper pre h.inj h.sys w112 w48 h.errno u4' tp53 h.sofar.kernel.current
          (by rw [ma]; exact .inl rfl) (by rw [ma]) (by rw [ma])
          (by rw [ma]; exact .inl rfl) hrf
          (reserve_heff pre h ma) post
      have site : HeapMmapSite u := ⟨by rw [ma]; exact .inl rfl, by rw [ma]; exact .inl rfl,
        by rw [ma], by rw [ma]⟩
      have shape := mmap_wrapper_siteReplies (c := c) h.sofar.kernel.current site (mmapFloor_of_private (by rw [ma])) post
      have r3 : word o.values 3 = 0 :=
        ck.1.trans ((gw 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans h.rbx)
      have r13 := ck.2.2.2.1.trans (gw 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      have r14 := ck.2.2.2.2.1.trans (gw 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      have r15 := ck.2.2.2.2.2.1.trans (gw 15 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      have rctl := ck.2.2.2.2.2.2.trans uctl
      rcases hR with ⟨hC, herr⟩ | ⟨p, hval, hP, hC, hp, floor, hpos, hle, unz, fresh, codeM⟩
      · -- nothing mapped: `MAP_FAILED`
        subst hC
        have cm : CallMem z o.store (fun _ => False) (mmapWrites c) :=
          cmG.mono (fun x hx => by unfold Outside at hx; omega) fun _ h => h
        have r0 : word o.values 0 = BitVec.allOnes 64 := by
          rw [rax, if_pos]
          · rfl
          · unfold ProvableZdr.Llama2c.Musl.Mman.mmapFix
            split
            · decide
            · exact herr
        obtain ⟨of, ex, apost⟩ := fail28 pre h e1 cm spaceG injo syso r0 r3 regs r13 r14 r15 rctl
        exact tailOf of ex apost shape tag
      · -- the reserve
        have hk : shiftCount 64 ((memLoad z (ctxAddr + BitVec.ofNat 64 48) 64).setWidth 8) < 64 := by
          unfold shiftCount; simp only [↓reduceIte]; omega
        obtain ⟨pc, two, -⟩ := resPages_facts _ hk hpos
        have tsz : LinuxUser.Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
        have bl : LinuxUser.Syscalls.Memory.Range.byteLength (resPages z <<< 12) =
            (resPages z).toNat * 4096 := by
          unfold LinuxUser.Syscalls.Memory.Range.byteLength; rw [pc]; rfl
        rw [pc] at unz fresh hC
        rw [bl] at hle
        subst hP hC
        have w12 : word o.values 12 = BitVec.ofNat 64 (resPages z).toNat := by
          rw [ck.2.2.1, u12, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have r0 : word o.values 0 = BitVec.ofNat 64 p := by
          have hlt : p < 2 ^ 47 := by omega
          have e : ProvableZdr.Llama2c.Musl.Mman.mmapFix u value = BitVec.ofNat 64 p := by
            unfold ProvableZdr.Llama2c.Musl.Mman.mmapFix
            rw [if_neg, hval]
            rintro ⟨h1, -⟩
            rw [hval] at h1
            have := congrArg BitVec.toNat h1
            rw [BitVec.toNat_ofNat] at this
            change p % 2 ^ 64 = 2 ^ 64 - 1 at this
            omega
          rw [rax, e, if_neg]
          intro hE
          unfold Musl.ErrorResult at hE
          have := BitVec.lt_def.1 hE
          rw [BitVec.toNat_ofNat] at this
          change 18446744073709547520 < p % 2 ^ 64 at this
          omega
        obtain ⟨k₁, v₂, hk₁, p29, atres⟩ := reserve_tail pre h cnt0 e1 hp floor two hle unz codeM cmG
          (by rw [spo]; exact fresh) spaceG
          injo syso r0 w12 r3 regs r13 r14 r15 rctl s
        have czo : o.store.current = some tid := cmG.kernel.current.trans cur
        have azo : TaskAlone o.store tid := cmG.kernel.taskAlone alone
        obtain ⟨b₂, hb₂⟩ := (((KeptBytes.store o.store (ctxAddr + BitVec.ofNat 64 48)
          (memLoad o.store (ctxAddr + BitVec.ofNat 64 48) 64 + 1)).trans (KeptBytes.store _
          (ctxAddr + BitVec.ofNat 64 72) (BitVec.ofNat 64 p + 4096))).trans (KeptBytes.store _
          (ctxAddr + BitVec.ofNat 64 40) (BitVec.ofNat 64 ((resPages z).toNat - 1)))).eq
        have seg := seg_res pre atres ((pathFlag (b := 28) (body := Fn.__malloc_alloc_meta.b28) rfl p29).trans outDF) (K := K) (L := L) (tid := tid) (α := α) (obs := obs) (acc := acc) (s := s)
          (by rw [hb₂]; exact czo) (by rw [hb₂]; exact azo.of_tasks rfl) (rs := rs ++ rs')
          (fun r hr => (List.mem_append.1 hr).elim (hrs r) (shape r))
        rw [callsObserved_append, ← List.append_assoc] at seg
        refine ⟨_, ret_call_next image "__malloc_alloc_meta" 28 _ s o _
          (Fn.__malloc_alloc_meta.b28 place___malloc_alloc_meta) (by rw [tag]; simp [Frame.accepts]) func_am rfl, ?_⟩
        have loc28 : ExpiryLocalImage image →
            ExpiryLocal image.code (blk 28 Fn.__malloc_alloc_meta.b28 o.values o.store s).cursor.body :=
          fun loc => loc "__malloc_alloc_meta" _ 28 _ func_am rfl
        exact (CallsInvariant.steps (b := resBudget) loc28 p29 seg).mono
          (Nat.le_trans (by omega) (Nat.le_max_right _ _))
  · intro _ _ _ hex; exact hex.elim

/-- The budget of path (vi) from block 27. -/
noncomputable abbrev mmapBudget : Nat :=
  30 + (1 + callsBudget image "__mmap" ProvableZdr.Llama2c.Musl.Mman.mmapDFSpec 0 + 1 + max 80 (30 + resBudget))

/-- **Paths (v) and (vi) through the call game**, from block 21 (no area in the reserve): the break,
then the reserve `mmap`. -/
theorem seg_new {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) (df : v[22] = c.call.args[22]) (r12 : word v 12 = 0) (cnt0 : Hm.ctx.availMetaAreaCount = 0)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {s : List (Frame KernelData)}
    (cur : z.current = some tid) (alone : TaskAlone z tid) {rs : List (KernelState × Decision)}
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc)
      (60 + max mmapBudget (max (30 + (30 + (max (30 + guardBudget) (30 + mmapBudget) + 2) + 2))
        (30 + (max 80 (30 + mmapBudget) + 2))))
      (acc ++ callsObserved obs rs) (blk 21 Fn.__malloc_alloc_meta.b21 v z s) :=
  seg_brk pre h df r12 cnt0 cur alone hrs fun _ _ _ _ h' c0 _ e1 cur' alone' hrs' df' =>
    seg_mmap pre h' df' c0 e1 cur' alone' hrs'

end ProvableZdr.Mallocng.AM
