import ProvableZdr.Mallocng.AllocMeta.Direction
import ProvableZdr.Mallocng.AllocMeta.Reserve
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds

/-!
# `alloc_meta`'s reserve path through the call game

Block 18 calls `__mprotect` (`SatisfiesCalls.call_cont`). A zero result goes through blocks 19 and
20 to the area's tail (`res_success`, `area_tail`); any other result calls `__errno_location`
(block 41, pure), finds an `errno` other than `ENOSYS` (block 42), and returns 0 (`res_fail_tail`).
Both ends close the contract's segment (`tail_returned`): `seg_res`.
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes StepsLe CalleeSavedKept)

set_option Elab.async false in
run_cmd do
  ProvableZdr.Llama2c.Registry.Replay.contract
    `LinuxUserProofs.Musl.errnoLocation_bounded `ProvableZdr.Mallocng.AM.ErrnoProof.bound
    [(`LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location, `ProvableZdr.Llama2c.Img.Fn.__errno_location)]

set_option maxRecDepth 8192 in
/-- `__errno_location` returns within three instructions. -/
theorem errno_within : ProvableZdr.Llama2c.SatisfiesWithin image "__errno_location" Musl.errnoLocationSpec (fun _ => 3) :=
  ProvableZdr.Llama2c.Musl.Stdio.within_of_registry ProvableZdr.Llama2c.Registry.__errno_location_satisfies
    (ErrnoProof.bound image place___errno_location (Image.ofList_entry namesNodup (i := 111) rfl))

/-- Callee-saved registers through a register update that keeps them. -/
theorem ck_of_keep {v u w : Regs}
    (keep : ∀ i (hi : i < Reg.count), i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → u[i] = v[i])
    (h : CalleeSavedKept u w) : CalleeSavedKept v w := by
  have g (i : Nat) (hi : i < Reg.count) (h2 : i ≠ 2) (h4 : i ≠ 4) (h6 : i ≠ 6) (h7 : i ≠ 7) :
      word u i hi = word v i hi := congrArg (Value.get 64) (keep i hi h2 h4 h6 h7)
  refine ⟨h.1.trans (g 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
    h.2.1.trans (g 5 (by decide) (by decide) (by decide) (by decide) (by decide)),
    h.2.2.1.trans (g 12 (by decide) (by decide) (by decide) (by decide) (by decide)),
    h.2.2.2.1.trans (g 13 (by decide) (by decide) (by decide) (by decide) (by decide)),
    h.2.2.2.2.1.trans (g 14 (by decide) (by decide) (by decide) (by decide) (by decide)),
    h.2.2.2.2.2.1.trans (g 15 (by decide) (by decide) (by decide) (by decide) (by decide)),
    h.2.2.2.2.2.2.trans ?_⟩
  exact ProvableZdr.Llama2c.savedControls_of_eq (g 53 (by decide) (by decide) (by decide) (by decide) (by decide))
    (by rw [keep 39 (by decide) (by decide) (by decide) (by decide) (by decide)])

set_option maxHeartbeats 2000000 in
/-- **A failed `__mprotect`, from block 19 to the return** (pure: `__errno_location` is a leaf). -/
theorem res_fail_run {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtRes c Hm v z) {o : CFG.Output Value KernelData Reg.count}
    {rs : List (KernelState × Decision)} (aft : AfterProtect c Hm z o rs)
    (ck : CalleeSavedKept v o.values) (bad : (word o.values 0).setWidth 32 ≠ 0) :
    ∃ of, ExecWithin image 80 (blk 19 Fn.__malloc_alloc_meta.b19 o.values o.store []) of ∧
      AmHeapPost c of (failHeap Hm) := by
  have code := pre.code
  have hs := pre.stack.1
  unfold amDepth at hs
  obtain ⟨-, -, hR, -⟩ := reserve_page h
  have pm := aft.mem
  have locs := location_of_perm pm.perm
  obtain ⟨-, -, -, errnoO, -⟩ := res_fail_heap pre h pm
  have big := Nat.le_mul_of_pos_left 4096 h.res
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have aw := h.apart (amScratchBase c, amDepth + 8) (by simp) _ hR
  simp only [NumDisjoint, Region.range, tb, amDepth] at aw
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  have off48 : ∀ i < 8, ¬ InRange (Hm.ctx.availMetaAreas, 4096) ((c.call.rsp - BitVec.ofNat 64 48).toNat + i) :=
    fun i hi hin => by have := hin.1; have := hin.2; rw [t48] at *; dsimp only at *; omega
  have rW48 : Readable o.store (c.call.rsp - BitVec.ofNat 64 48) 8 := cm_readable pm.cm w48.1 off48
  have wW48 : Writable c.E.code o.store (c.call.rsp - BitVec.ofNat 64 48) 8 :=
    writable_of_view (fun i hi => pm.cm.maps _ (off48 i hi)) locs w48.2
  -- block 19
  obtain ⟨v₁, st19, k₁⟩ := b19_step o.values o.store []
  rw [if_neg bad] at st19
  have v14 : word v₁ 4 = c.call.rsp - 40 :=
    (congrArg (Value.get 64) (k₁ 4 (by decide) (by decide))).trans aft.regs
  have s48 : word v₁ 4 - 8 = c.call.rsp - BitVec.ofNat 64 48 := by rw [v14, BitVec.sub_sub]; rfl
  -- block 41
  obtain ⟨u, st41, u4, ku⟩ := b41_call v₁ o.store [] (by rw [s48, ← code]; exact wW48)
  rw [s48] at st41 u4
  generalize hzf : memStore o.store (c.call.rsp - BitVec.ofNat 64 48) (0x406cb6 : BitVec 64) = zf at st41
  have kb : KeptBytes o.store zf [(c.call.rsp - BitVec.ofNat 64 48, 8)] := hzf ▸ KeptBytes.store _ _ _
  have u53 : word u 53 = c.tp := by
    rw [show word u 53 = word v₁ 53 from congrArg (Value.get 64) (ku 53 (by decide) (by decide)),
      show word v₁ 53 = word o.values 53 from congrArg (Value.get 64) (k₁ 53 (by decide) (by decide))]
    exact (congrArg Prod.fst ck.2.2.2.2.2.2).trans ((congrArg Prod.fst h.frame.ctl).trans pre.fs)
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  have ldtp : memLoad zf c.tp 64 = c.tp := by
    rw [kb.load_disj (fun x y hx hy ne cell l1 => by rw [locs] at l1 ⊢; exact h.inj x y hx hy ne cell l1)
      (by omega) (fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        refine ⟨by rw [t48]; have := h.frame.ret.1.1; omega, ?_⟩
        simp only [NumDisjoint]; rw [t48]; omega)]
    exact errnoO.2.1
  have hpre : Musl.errnoLocationSpec.pre (u, zf) u zf := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · change Readable zf (word u 53) 8; rw [u53]; exact kb.readable errnoO.1
    · change Readable zf (word u 4) 8; rw [u4]; exact kb.readable rW48
    · change (memLoad zf (word u 4) 64).toNat < _
      rw [u4, ← hzf, memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (by rw [← code]; exact wW48)]
      decide
  obtain ⟨o', ⟨o0, o4, okb, otag, ostore⟩, cont⟩ := ProvableZdr.Llama2c.StepsLe.call errno_within func_am st41 hpre
  have accept : Frame.accepts (some ⟨64, 0x406cb6⟩) o'.tag = true := by
    rw [otag]; change Frame.accepts _ (some ⟨64, memLoad zf (word u 4) 64⟩) = true
    rw [u4, ← hzf, memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (by rw [← code]; exact wW48)]
    simp [Frame.accepts]
  have p41 := cont _ accept (Thread.enter_of_blocks func_am (body := Fn.__malloc_alloc_meta.b42 place___malloc_alloc_meta)
    rfl o'.values o'.store [])
  rw [ostore] at p41
  -- the state at block 42
  have pm' : ProtMem c Hm z zf := hzf ▸ ProtMem.store pre h pm _
  have gk (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h4 : i ≠ 4) (h19 : i ≠ 19) :
      o'.values[i] = o.values[i] :=
    (okb.get i hi (by simp [h0, h4])).trans ((ku i hi h4).trans (k₁ i hi h19))
  have ck₃ : CalleeSavedKept v o'.values := by
    have g' (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h4 : i ≠ 4) (h19 : i ≠ 19) :
        word o'.values i hi = word o.values i hi := congrArg (Value.get 64) (gk i hi h0 h4 h19)
    refine ⟨(g' 3 (by decide) (by decide) (by decide) (by decide)).trans ck.1,
      (g' 5 (by decide) (by decide) (by decide) (by decide)).trans ck.2.1,
      (g' 12 (by decide) (by decide) (by decide) (by decide)).trans ck.2.2.1,
      (g' 13 (by decide) (by decide) (by decide) (by decide)).trans ck.2.2.2.1,
      (g' 14 (by decide) (by decide) (by decide) (by decide)).trans ck.2.2.2.2.1,
      (g' 15 (by decide) (by decide) (by decide) (by decide)).trans ck.2.2.2.2.2.1, ?_⟩
    refine Eq.trans ?_ ck.2.2.2.2.2.2
    exact ProvableZdr.Llama2c.savedControls_of_eq (g' 53 (by decide) (by decide) (by decide) (by decide))
      (by rw [gk 39 (by decide) (by decide) (by decide) (by decide)])
  have r4 : word o'.values 4 = c.call.rsp - 40 := by
    change o'.values[4].get 64 = _
    rw [o4]; change word u 4 + 8 = _; rw [u4]; exact sub48_add8 _
  have fr₃ := frame_after pre h pm' ck₃ r4
  have e0 : word o'.values 0 = errnoAddr c.tp := by
    change o'.values[0].get 64 = _
    rw [o0]; change Musl.errnoSlot zf (word u 53) = _
    unfold Musl.errnoSlot; rw [u53, ldtp]; rfl
  have rbx : word o'.values 3 = 0 := ck₃.1.trans h.rbx
  have ne38 : memLoad zf (errnoAddr c.tp) 32 ≠ 38 := by
    rw [kb.load_disj (fun x y hx hy ne cell l1 => by rw [locs] at l1 ⊢; exact h.inj x y hx hy ne cell l1)
      (by omega) (fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        refine ⟨by rw [t48]; have := h.frame.ret.1.1; omega, ?_⟩
        simp only [NumDisjoint]; rw [t48]
        have := pre.tlsApart.2; simp only [NumDisjoint, tb, amDepth] at this; omega)]
    exact aft.fail bad
  obtain ⟨of, ex, post⟩ := res_fail_tail pre h pm' fr₃ e0 rbx ne38
  have hl41 : ((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 41).length ≤ 10 := by decide
  refine ⟨of, ((ProvableZdr.Llama2c.StepsLe.blockAt func_am st19 (n := 12) (by decide)).trans p41 |>.exec ex).mono
    ?_, post⟩
  change 12 + (max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 41).length - 0) +
    (3 + 1)) + 30 ≤ 80
  omega

/-- **After `__mprotect`, from block 19 to the return**, either way. -/
theorem res_after_run {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtRes c Hm v z) {o : CFG.Output Value KernelData Reg.count}
    {rs : List (KernelState × Decision)} (aft : AfterProtect c Hm z o rs)
    (ck : CalleeSavedKept v o.values) :
    ∃ of H', ExecWithin image 80 (blk 19 Fn.__malloc_alloc_meta.b19 o.values o.store []) of ∧
      AmHeapPost c of H' := by
  by_cases ok : (word o.values 0).setWidth 32 = 0
  · obtain ⟨k, v₂, hk, p, att⟩ := res_success pre h aft ck ok []
    obtain ⟨of, ex, post⟩ := area_tail pre att
    exact ⟨of, _, (ProvableZdr.Llama2c.StepsLe.exec ⟨k, hk, p⟩ ex).mono (by omega), post⟩
  · obtain ⟨of, ex, post⟩ := res_fail_run pre h aft ck ok
    exact ⟨of, _, ex, post⟩

theorem callsObserved_append {α : Type} (obs : KernelState → Decision → List α)
    (rs rs' : List (KernelState × Decision)) :
    callsObserved obs (rs ++ rs') = callsObserved obs rs ++ callsObserved obs rs' := by
  unfold callsObserved; rw [List.flatMap_append]

set_option maxHeartbeats 1000000 in
/-- **The reserve path through the call game**, from block 18. -/
theorem seg_res {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtRes c Hm v z) (df : v[22] = c.call.args[22]) {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {s : List (Frame KernelData)}
    (cur : z.current = some tid) (alone : TaskAlone z tid) {rs : List (KernelState × Decision)}
    (hrs : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    CallsSegment L tid obs (CallsEnd image amSiteSpec c s tid obs acc)
      (30 + (1 + callsBudget image "__mprotect" ProvableZdr.Llama2c.Musl.Mman.mprotectDFSpec 0 + 1 + 80))
      (acc ++ callsObserved obs rs) (blk 18 Fn.__malloc_alloc_meta.b18 v z s) := by
  have code := pre.code
  have st : amDepth ≤ c.call.rsp.toNat ∧ Readable z (amScratchBase c) amDepth ∧
      Writable c.E.code z (amScratchBase c) amDepth := ⟨pre.stack.1, h.win.1, h.win.2⟩
  have w48 := win st (k := 48) (n := 8) (by decide) (by decide)
  have rsp' : word v 4 - 8 = c.call.rsp - BitVec.ofNat 64 48 := by
    rw [h.frame.rsp]; rw [BitVec.sub_sub]; rfl
  obtain ⟨u, st18, u2, u4, u6, u7, keep⟩ := b18_call v z s (by rw [rsp', ← code]; exact w48.2)
  have entered : Thread.enterFn image "__mprotect" u (memStore z (word v 4 - 8) (0x406b17 : BitVec 64))
      (.call "__malloc_alloc_meta" 19 (some ⟨64, 0x406b17⟩) :: s) =
      some (ProvableZdr.Llama2c.Musl.Mman.atBlock 0 Fn.__mprotect.b0 u (memStore z (word v 4 - 8) (0x406b17 : BitVec 64))
        (.call "__malloc_alloc_meta" 19 (some ⟨64, 0x406b17⟩) :: s)) := by
    rw [Thread.enterFn_of_func ProvableZdr.Llama2c.Musl.Mman.func___mprotect]; rfl
  obtain ⟨n, t₁, path, hn, step, hfn, hst, -⟩ := steps_to_last (t := blk 18 Fn.__malloc_alloc_meta.b18 v z s)
    func_am (by rw [st18, entered]; simp)
  have hn' : n < 30 := by
    have : max 1 (((Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).counts 18).length - 0) ≤ 30 := by
      decide
    exact Nat.lt_of_lt_of_le hn this
  have loc18 : ExpiryLocalImage image → ExpiryLocal image.code (blk 18 Fn.__malloc_alloc_meta.b18 v z s).cursor.body :=
    fun loc => loc "__malloc_alloc_meta" _ 18 _ func_am rfl
  refine (CallsInvariant.steps (b := 1 + callsBudget image "__mprotect" ProvableZdr.Llama2c.Musl.Mman.mprotectDFSpec 0 + 1 + 80)
    loc18 path ?_).mono (by omega)
  have kb : KeptBytes z (memStore z (word v 4 - 8) (0x406b17 : BitVec 64)) [(word v 4 - 8, 8)] :=
    KeptBytes.store z _ _
  obtain ⟨b, hb⟩ := kb.eq
  have cur₀ : (memStore z (word v 4 - 8) (0x406b17 : BitVec 64)).current = some tid := by rw [hb]; exact cur
  have alone₀ : TaskAlone (memStore z (word v 4 - 8) (0x406b17 : BitVec 64)) tid := by
    rw [hb]; exact alone.of_tasks rfl
  apply SatisfiesCalls.call_cont ProvableZdr.Llama2c.Musl.Mman.mprotect_df_satisfies (c := (⟨u, memStore z (word v 4 - 8) (0x406b17 : BitVec 64)⟩ : Call))
    (Nat.zero_le _) (mprotect_pre pre h u2 u4 u6 u7 (keep 53 (by decide) (by decide) (by decide) (by decide) (by decide)))
    cur₀ alone₀
    (fun hi => (stepsN_expiredKernel hi (loc18 hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (by rw [step, st18, hfn, hst])
  · rintro o rs' ⟨post, wrapperDF⟩
    have pushDF : u[22] = v[22] := by apply keep <;> decide
    have outDF : o.values[22] = c.call.args[22] := wrapperDF.trans (pushDF.trans df)
    have aft := mprotect_after pre h u2 u4 u6 u7 (keep 53 (by decide) (by decide) (by decide) (by decide) (by decide)) post
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ret, -⟩ := post
    have ck : CalleeSavedKept v o.values := ck_of_keep keep ret.2.2
    obtain ⟨of, H', ex, apost⟩ := res_after_run pre h aft ck
    rw [hfn, hst]
    refine ⟨_, ret_call_next image "__malloc_alloc_meta" 19 _ s o _ (Fn.__malloc_alloc_meta.b19 place___malloc_alloc_meta)
      (by rw [aft.ret]; simp [Frame.accepts]) func_am rfl, ?_⟩
    have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := amSiteSpec) (c := c) (s := s) (acc := acc) (rs := rs ++ rs')
      (L := L) (tid := tid) (obs := obs) (t := blk 19 Fn.__malloc_alloc_meta.b19 o.values o.store []) ex rfl
      (fun loc => loc "__malloc_alloc_meta" _ 19 _ func_am rfl)
      ⟨fun r hr => (List.mem_append.1 hr).elim (hrs r) (aft.shape r), H', apost,
        (congrArg (Value.get 1) ((returnFlag (b := 19) (body := Fn.__malloc_alloc_meta.b19) rfl ex).trans outDF)).trans pre.df⟩ (amPost_kept c (rs ++ rs'))
    rw [callsObserved_append, ← List.append_assoc] at seg
    exact seg
  · intro _ _ _ hex; exact hex.elim

end ProvableZdr.Mallocng.AM
