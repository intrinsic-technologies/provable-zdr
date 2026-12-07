import ProvableZdr.Llama2c.Parts.Tokenizer.FileNtfFrame.Frame

/-!
Preserve the smaller write window through heap updates and the return sequence.
For a mapped group the two frames coincide, so the original mapped-tail theorem applies.
-/

namespace ProvableZdr.Mallocng.Ntf.FileFrame

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

/-- Memory `mm` in the middle of a run of `nontrivial_free` on context `c`, with heap `X`: the
heap is laid out and realised, the writes stay in the stack and `H.footprint`, and the pushed
RBX and the return address are intact. -/
structure MidMem (c : NtfCtx) (X : HeapState) (mm : KernelData) : Prop where
  lay : HeapLayout c.E X
  mem : HeapMem c.E mm X
  inj : AllInjective mm
  kept : KeptBytes c.call.mem mm (c.fileStack :: c.H.footprint)
  push : memLoad mm (c.call.rsp - 8) 64 = word c.call.args 3
  ret : memLoad mm c.call.rsp 64 = c.call.ret

section Mid

variable {c : NtfCtx} (hp : NtfPre c c.call.args c.call.mem) (he : Entry c c.call.args c.call.mem)
include hp he

theorem rsp_ge : 64 ≤ c.call.rsp.toNat := by
  have := hp.stackLow; have := he.len; omega

theorem rsp_slots_low : (c.call.rsp - 8).toNat + 16 ≤ Memory.userLimit := by
  rw [he.rsp8]; have := hp.stackHigh; have := rsp_ge hp he; omega

/-- **A store the run makes**: it realises the new heap `Y`, lands in the stack or the footprint,
and misses the pushed RBX and the return address. -/
theorem MidMem.store {X Y : HeapState} {mm : KernelData} (hm : MidMem c X mm)
    (hlY : HeapLayout c.E Y) {x : BitVec 64} {n : Nat} (val : BitVec n)
    (hmemY : HeapMem c.E (memStore mm x val) Y) {r : Range} (hr : r ∈ c.fileStack :: c.H.footprint)
    (hx : Within (x, n / 8) r) (hlow : r.1.toNat + r.2 ≤ Memory.userLimit)
    (hapart : NumDisjoint (x, n / 8) (c.call.rsp - 8, 16)) : MidMem c Y (memStore mm x val) := by
  have hxl : x.toNat + n / 8 ≤ Memory.userLimit := by unfold Within at hx; simp only at hx; omega
  have hsl := rsp_slots_low hp he
  have e8 := he.rsp8
  have hge := rsp_ge hp he
  refine ⟨hlY, hmemY, hm.inj.of_space (KeptBytes.store mm x val).space,
    kept_into hm.kept val hr hx hlow, ?_, ?_⟩
  · rw [load_store_apart hm.inj rfl (by omega) hxl (by
      unfold NumDisjoint at hapart ⊢; simp only at hapart ⊢; omega)]
    exact hm.push
  · rw [load_store_apart hm.inj rfl (by omega) hxl (by
      unfold NumDisjoint at hapart ⊢; simp only at hapart ⊢; omega)]
    exact hm.ret

/-- A meta struct of `H` is apart from the pushed RBX and the return address. -/
theorem struct_apart_slots {a : BitVec 64} (ha : a ∈ c.H.metaAddrs ++ c.H.freeAddrs) :
    NumDisjoint (a, metaBytes) (c.call.rsp - 8, 16) :=
  stack_struct hp (stack_within hp he (by rw [he.rsp8]; have := he.len; omega)
    (by rw [he.rsp8]; have := rsp_ge hp he; omega)) ha

/-- The context is apart from the pushed RBX and the return address. -/
theorem ctx_apart_slots : NumDisjoint (ctxAddr, ctxSize) (c.call.rsp - 8, 16) :=
  stack_ctx hp (stack_within hp he (by rw [he.rsp8]; have := he.len; omega)
    (by rw [he.rsp8]; have := rsp_ge hp he; omega))

/-- **The return** (block 13): pop RBX, return; RAX and RDX as the run left them. -/
theorem ret13 {X : HeapState} {mm : KernelData} (hm : MidMem c X mm) {v : Regs}
    (hk : NKeep c.call.args v) (h4 : Value.get 64 v[4] = c.call.rsp - 24) :
    ∃ o, ExecWithin image 3 (atBlock 13 Fn.nontrivial_free.b13 v mm) o ∧ c.call.Returns o ∧
      o.store = mm ∧ o.values[0] = v[0] ∧ o.values[2] = v[2] := by
  obtain ⟨wpush, wret⟩ := slots_within hp he
  have rS : Readable c.call.mem c.fileStack.1 c.fileStack.2 := hp.stackRW.1
  have rpush : Readable mm (c.call.rsp - 8) 8 := hm.kept.readable (rS.sub wpush.1 wpush.2)
  have rret : Readable mm c.call.rsp 8 := hm.kept.readable (rS.sub wret.1 wret.2)
  obtain ⟨ar1, ar2, ar3⟩ := rsp_arith c.call.rsp
  obtain ⟨o, s13, hst, htag, ho4, ho3, ho0, ho2, k13⟩ := b13_step v mm
    (by rw [h4, ar1]; exact rpush) (by rw [h4, ar2]; exact rret)
    (by rw [h4, ar2, hm.ret]; exact hp.retOk)
  refine ⟨o, ExecWithin.doneAt func_nontrivial_free (n := 3) s13 (by decide), ⟨?_, ?_, ?_⟩,
    hst, ho0, ho2⟩
  · rw [htag, h4, ar2, hm.ret]
  · show Value.get 64 o.values[4] = Value.get 64 c.call.args[4] + 8
    rw [ho4, h4, ar3]; rfl
  · obtain ⟨k5, k12, k13', k14, k15, k53⟩ := hk.trans k13
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Value.get 64 o.values[3] = Value.get 64 c.call.args[3]
      rw [ho3, h4, ar1, hm.push]; rfl
    · exact k5
    · exact k12
    · exact k13'
    · exact k14
    · exact k15
    · exact k53

/-- **Several stores the run makes**, given as a `KeptBytes` write set: each write lands in the
stack or the footprint and misses the pushed RBX and the return address. -/
theorem MidMem.writes {X Y : HeapState} {mm mm' : KernelData} (hm : MidMem c X mm)
    (hlY : HeapLayout c.E Y) (hmemY : HeapMem c.E mm' Y) {W : List Range}
    (hk : KeptBytes mm mm' W)
    (hW : ∀ w ∈ W, ∃ r ∈ c.fileStack :: c.H.footprint, r.1.toNat ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ r.1.toNat + r.2 ∧ r.1.toNat + r.2 ≤ Memory.userLimit)
    (hap : ∀ w ∈ W, NumDisjoint w (c.call.rsp - 8, 16)) : MidMem c Y mm' := by
  have hsl := rsp_slots_low hp he
  have e8 := he.rsp8
  have hge := rsp_ge hp he
  have hlowW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit := fun w hw => by
    obtain ⟨r, -, -, h2, h3⟩ := hW w hw; omega
  refine ⟨hlY, hmemY, hm.inj.of_space hk.space, hm.kept.absorb hk hW, ?_, ?_⟩
  · rw [hk.load_disj hm.inj (by omega) fun w hw => ⟨hlowW w hw, by
      have := hap w hw; unfold NumDisjoint at this ⊢; simp only at this ⊢; omega⟩]
    exact hm.push
  · rw [hk.load_disj hm.inj (by omega) fun w hw => ⟨hlowW w hw, by
      have := hap w hw; unfold NumDisjoint at this ⊢; simp only at this ⊢; omega⟩]
    exact hm.ret

/-- A write inside a meta struct of `H` meets the conditions of `MidMem.writes`. -/
theorem struct_write {a : BitVec 64} (ha : a ∈ c.H.metaAddrs ++ c.H.freeAddrs) {w : Range}
    (hw : Within w (a, metaBytes)) :
    (∃ r ∈ c.fileStack :: c.H.footprint, r.1.toNat ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ r.1.toNat + r.2 ∧ r.1.toNat + r.2 ≤ Memory.userLimit) ∧
      NumDisjoint w (c.call.rsp - 8, 16) :=
  ⟨⟨(a, metaBytes), struct_in_foot ha c.fileStack, hw.1, hw.2, he.wf.layout.struct_low ha⟩,
    NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (struct_apart_slots hp he ha)⟩

/-- A write inside the context meets the conditions of `MidMem.writes`. -/
theorem ctx_write {w : Range} (hw : Within w (ctxAddr, ctxSize)) :
    (∃ r ∈ c.fileStack :: c.H.footprint, r.1.toNat ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ r.1.toNat + r.2 ∧ r.1.toNat + r.2 ≤ Memory.userLimit) ∧
      NumDisjoint w (c.call.rsp - 8, 16) :=
  ⟨⟨(ctxAddr, ctxSize), ctx_in_foot c.H c.fileStack, hw.1, hw.2,
    by rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega⟩,
    NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (ctx_apart_slots hp he)⟩

/-- **`free_meta(g)`** (block 50, then 66 or 51, then 13): zero the meta, queue it at the tail
of the free ring, return. -/
theorem freeMeta_tail {X : HeapState} {mm : KernelData} (hm : MidMem c X mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (hiss : X.Issued c.g.addr) (hnot : c.g.addr ∉ X.metaAddrs ++ X.freeAddrs)
    (hsub : ∀ a ∈ X.metaAddrs ++ X.freeAddrs, a ∈ c.H.metaAddrs ++ c.H.freeAddrs)
    (hlink : ∀ f0 fs, X.frees = f0 :: fs → f0.prev = X.freeAddrs.getLastD 0) :
    ∃ o, ExecWithin image 24 (atBlock 50 Fn.nontrivial_free.b50 v mm) o ∧ c.call.Returns o ∧
      HeapMem c.E o.store (freeQueue X c.g.addr) ∧ o.values[0] = v[0] ∧ o.values[2] = v[2] ∧
      KeptBytes c.call.mem o.store (c.fileStack :: c.H.footprint) := by
  have hgH : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  have hl := hm.lay
  have hlow := hl.unused_low hiss hnot
  unfold metaBytes at hlow
  obtain ⟨hrdG, hwrG⟩ := hm.mem.unused_rw hl hiss hnot
  rw [hp.codeOk] at hwrG
  have e8 : (c.g.addr + 8).toNat = c.g.addr.toNat + 8 :=
    toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
  have e16 : (c.g.addr + 16).toNat = c.g.addr.toNat + 16 :=
    toNat_add_small (c := 16) (by unfold Memory.userLimit at *; omega)
  have e32 : (c.g.addr + 32).toNat = c.g.addr.toNat + 32 :=
    toNat_add_small (c := 32) (by unfold Memory.userLimit at *; omega)
  have wG : ∀ {x : BitVec 64} {n : Nat}, c.g.addr.toNat ≤ x.toNat →
      x.toNat + n ≤ c.g.addr.toNat + 40 → Within (x, n) (c.g.addr, metaBytes) :=
    fun h1 h2 => ⟨h1, by unfold metaBytes; exact h2⟩
  -- the three zeroing stores keep `X`
  have hm1 := hm.store hp he hl (0 : BitVec 64)
    (hm.mem.storeUnused hl hm.inj hiss hnot _ (by rw [e32]; omega) (by rw [e32]; unfold metaBytes; omega))
    (struct_in_foot hgH c.fileStack) (wG (by rw [e32]; omega) (by rw [e32]; omega))
    (he.wf.layout.struct_low hgH)
    (NumDisjoint.within (wG (by rw [e32]; omega) (by rw [e32]; omega)) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (struct_apart_slots hp he hgH))
  have hm2 := hm1.store hp he hl (0 : BitVec 128)
    (hm1.mem.storeUnused hl hm1.inj hiss hnot _ (Nat.le_refl _) (by unfold metaBytes; omega))
    (struct_in_foot hgH c.fileStack) (wG (Nat.le_refl _) (by omega)) (he.wf.layout.struct_low hgH)
    (NumDisjoint.within (wG (Nat.le_refl _) (by omega)) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (struct_apart_slots hp he hgH))
  have hm3 := hm2.store hp he hl (0 : BitVec 128)
    (hm2.mem.storeUnused hl hm2.inj hiss hnot _ (by rw [e16]; omega) (by rw [e16]; unfold metaBytes; omega))
    (struct_in_foot hgH c.fileStack) (wG (by rw [e16]; omega) (by rw [e16]; omega))
    (he.wf.layout.struct_low hgH)
    (NumDisjoint.within (wG (by rw [e16]; omega) (by rw [e16]; omega)) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (struct_apart_slots hp he hgH))
  -- the free ring's head
  have hfh : (HeapState.ctxField 0x10 8 X.freeHead) ∈ X.fields :=
    HeapState.ctx_mem_fields (by unfold HeapState.ctxFields; simp)
  obtain ⟨hrH, hlH⟩ := hm3.mem.fields _ hfh
  have hrH' : Readable (memStore (memStore (memStore mm (c.g.addr + 32) (0 : BitVec 64)) c.g.addr
      (0 : BitVec 128)) (c.g.addr + 16) (0 : BitVec 128)) (ctxAddr + 0x10) 8 := hrH
  have hlH' : memLoad (memStore (memStore (memStore mm (c.g.addr + 32) (0 : BitVec 64)) c.g.addr
      (0 : BitVec 128)) (c.g.addr + 16) (0 : BitVec 128)) (ctxAddr + 0x10) 64 = X.freeHead :=
    hlH.trans (BitVec.setWidth_eq _)
  obtain ⟨v', s50, k50, e0, e2, e3, e4, e23, e1⟩ := b50_step v mm h3
    (hwrG.sub (by rw [e32]; omega) (by rw [e32]; unfold metaBytes; omega))
    ((hwrG.sub (Nat.le_refl _) (by unfold metaBytes; omega)).memStore _ _)
    (((hwrG.sub (by rw [e16]; omega) (by rw [e16]; unfold metaBytes; omega)).memStore _ _).memStore _ _)
    hrH' hlH'
  have h3' : Value.get 64 v'[3] = c.g.addr := by rw [e3]; exact h3
  have h4' : Value.get 64 v'[4] = c.call.rsp - 24 := by rw [e4]; exact h4
  cases hfr : X.frees with
  | nil =>
    have hh0 : X.freeHead = 0 := by unfold HeapState.freeHead HeapState.freeAddrs; rw [hfr]; rfl
    rw [hh0, ite_eq_left rfl] at s50
    obtain ⟨v'', s66, k66, f0, f2, f3, f4⟩ := b66_step' v' _ h3'
      ((((hwrG.sub (Nat.le_refl _) (by unfold metaBytes; omega)).memStore _ _).memStore _ _).memStore _ _)
      ((hm3.mem.ctxRW.2.sub (show ctxAddr.toNat ≤ (ctxAddr + 0x10).toNat by
          rw [freeHeadAddr_toNat]; omega) (by rw [freeHeadAddr_toNat]; unfold ctxSize; omega)
        |>.memStore _ _) |> (hp.codeOk ▸ ·))
    rw [e23, h23] at s66
    have hmemQ := HeapMem.freeQueueEmpty hl hm3.mem hm3.inj hiss hnot hfr
    have hkQ := (KeptBytes.store (memStore (memStore (memStore mm (c.g.addr + 32) (0 : BitVec 64))
        c.g.addr (0 : BitVec 128)) (c.g.addr + 16) (0 : BitVec 128)) c.g.addr (pairOf c.g.addr)).trans
      (KeptBytes.store (memStore (memStore (memStore (memStore mm (c.g.addr + 32) (0 : BitVec 64))
        c.g.addr (0 : BitVec 128)) (c.g.addr + 16) (0 : BitVec 128)) c.g.addr (pairOf c.g.addr))
        (ctxAddr + 0x10) c.g.addr)
    have hmQ := hm3.writes hp he (hl.queueFree hiss hnot) hmemQ hkQ
      (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (struct_write hp he hgH (wG (Nat.le_refl _) (by omega))).1
        · exact (ctx_write hp he (show Within (ctxAddr + 0x10, 64 / 8) (ctxAddr, ctxSize) by
            simp only [Within]; rw [freeHeadAddr_toNat]; unfold ctxSize; omega)).1)
      (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (struct_write hp he hgH (wG (Nat.le_refl _) (by omega))).2
        · exact (ctx_write hp he (show Within (ctxAddr + 0x10, 64 / 8) (ctxAddr, ctxSize) by
            simp only [Within]; rw [freeHeadAddr_toNat]; unfold ctxSize; omega)).2)
    obtain ⟨o, x13, hret, hst, ho0, ho2⟩ := ret13 hp he hmQ ((hk.trans k50).trans k66)
      (by rw [f4]; exact h4')
    refine ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s50
      (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s66 x13)).mono
      (by omega), hret, hst ▸ hmQ.mem, by rw [ho0, f0, e0], by rw [ho2, f2, e2], hst ▸ hmQ.kept⟩
  | cons f0 fs =>
    have hhdF : f0.addr ∈ X.freeAddrs := by
      unfold HeapState.freeAddrs; rw [hfr]; exact List.mem_cons_self
    have htlF : X.freeAddrs.getLastD 0 ∈ X.freeAddrs := by
      unfold HeapState.freeAddrs; rw [hfr]
      rw [List.getLastD_eq_getLast?]; simp [List.getLast?_eq_some_getLast, List.getLast_mem]
    have hhdX : f0.addr ∈ X.metaAddrs ++ X.freeAddrs := List.mem_append_right _ hhdF
    have htlX : X.freeAddrs.getLastD 0 ∈ X.metaAddrs ++ X.freeAddrs := List.mem_append_right _ htlF
    have hne0 : f0.addr ≠ 0 := hl.meta_ne_zero hhdX
    have hhH : X.freeHead = f0.addr := by
      unfold HeapState.freeHead HeapState.freeAddrs; rw [hfr]; rfl
    rw [hhH, ite_eq_right hne0] at s50
    rw [hhH] at e1
    have hpv : (⟨f0.addr, 8, f0.prev⟩ : Field) ∈ X.fields := by
      unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
      have hf0 : f0 ∈ X.frees := by rw [hfr]; exact List.mem_cons_self
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨f0, hf0,
        by simp [HeapState.freeFieldsOf]⟩))))
    obtain ⟨tlm, htlm, htlma⟩ := List.mem_map.1 htlF
    have hnx : (⟨X.freeAddrs.getLastD 0 + 8, 8, tlm.next⟩ : Field) ∈ X.fields := by
      unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨tlm, htlm,
        by simp [HeapState.freeFieldsOf, htlma]⟩))))
    obtain ⟨hrP, hlP⟩ := hm3.mem.fields _ hpv
    obtain ⟨hrdT, hwrT⟩ := HeapInv.struct_writable hl hm3.mem htlX
    obtain ⟨hrdH, hwrH⟩ := HeapInv.struct_writable hl hm3.mem hhdX
    rw [hp.codeOk] at hwrT hwrH
    have dP := hl.unused_apart hiss hnot hpv
    have dN := hl.unused_apart hiss hnot hnx
    have hmemQ := HeapMem.freeQueueCons hl hm3.mem hm3.inj hiss hnot hfr
    have hlT : memLoad (memStore (memStore (memStore mm (c.g.addr + 32) (0 : BitVec 64)) c.g.addr
        (0 : BitVec 128)) (c.g.addr + 16) (0 : BitVec 128)) f0.addr 64 = X.freeAddrs.getLastD 0 := by
      rw [← hlink f0 fs hfr]; exact hlP.trans (BitVec.setWidth_eq _)
    generalize hM : memStore (memStore (memStore mm (c.g.addr + 32) (0 : BitVec 64)) c.g.addr
        (0 : BitVec 128)) (c.g.addr + 16) (0 : BitVec 128) = M3 at hm3 s50 hrP hlP hrdT hwrT hrdH hwrH hmemQ hlT
    generalize hT : X.freeAddrs.getLastD 0 = tl at htlF htlX hnx hrdT hwrT dN hmemQ hlT
    generalize hD : f0.addr = hd at hhdF hhdX hne0 s50 e1 hpv hrP hrdH hwrH dP hmemQ hlT
    have hlowH := hl.struct_low hhdX
    have hlowT := hl.struct_low htlX
    unfold metaBytes at hlowH hlowT
    have eT : (tl + 8).toNat = tl.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
    unfold NumDisjoint at dP dN; simp only [Field.range] at dP dN; unfold metaBytes at dP dN
    rw [eT] at dN
    have hwG3 : Writable image.code M3 c.g.addr 40 := by
      rw [← hM]; exact ((hwrG.memStore _ _).memStore _ _).memStore _ _
    have hrG3 : Readable M3 c.g.addr 40 := by
      rw [← hM]; exact ((hrdG.memStore _ _).memStore _ _).memStore _ _
    have hk1 := KeptBytes.store M3 (c.g.addr + 8) hd
    have hk2 := hk1.trans (KeptBytes.store _ c.g.addr tl)
    have hk3 := hk2.trans (KeptBytes.store _ (tl + 8) c.g.addr)
    have hk4 := hk3.trans (KeptBytes.store _ hd c.g.addr)
    have hlsa := fun (mx : KernelData) (hs : Memory.space mx = Memory.space M3) (x y : BitVec 64)
        (val : BitVec 64) (hx : x.toNat + 8 ≤ Memory.userLimit) (hy : y.toNat + 8 ≤ Memory.userLimit)
        (hd' : NumDisjoint (x, 8) (y, 8)) =>
      (load_store_apart (v := val) hm3.inj hs hx hy hd' : memLoad (memStore mx y val) x 64 = memLoad mx x 64)
    have hl3 : memLoad (memStore (memStore (memStore M3 (c.g.addr + 8) hd) c.g.addr tl) (tl + 8)
        c.g.addr) (c.g.addr + 8) 64 = hd := by
      rw [hlsa _ hk2.space _ _ _ (by rw [e8]; omega) (by rw [eT]; omega)
          (by unfold NumDisjoint; simp only; rw [e8, eT]; omega),
        hlsa _ hk1.space _ _ _ (by rw [e8]; omega) (by omega)
          (by unfold NumDisjoint; simp only; rw [e8]; omega)]
      exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
        (hwG3.sub (by rw [e8]; omega) (by rw [e8]; omega))
    obtain ⟨v'', s51, k51, f0', f2, f3, f4⟩ := b51_step v' M3 (ga := c.g.addr) (hd := hd) (tl := tl)
      h3' e1 (hwG3.sub (by rw [e8]; omega) (by rw [e8]; omega)) (hrP.memStore _ _)
      (by rw [hlsa _ rfl _ _ _ (by omega) (by rw [e8]; omega)
            (by unfold NumDisjoint; simp only; rw [e8]; omega)]; exact hlT)
      ((hwG3.sub (Nat.le_refl _) (by omega)).memStore _ _)
      (((hwrT.sub (by rw [eT]; omega) (by rw [eT]; unfold metaBytes; omega)).memStore _ _).memStore _ _)
      ((((hrG3.sub (by rw [e8]; omega) (by rw [e8]; omega))).memStore _ _).memStore _ _
        |>.memStore _ _)
      hl3
      ((((hwrH.sub (Nat.le_refl _) (by unfold metaBytes; omega)).memStore _ _).memStore _ _).memStore _ _)
    have hmQ := hm3.writes hp he (hl.queueFree hiss hnot) hmemQ hk4
      (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with ((rfl | rfl) | rfl) | rfl
        · exact (struct_write hp he hgH (wG (by rw [e8]; omega) (by rw [e8]; omega))).1
        · exact (struct_write hp he hgH (wG (Nat.le_refl _) (by omega))).1
        · exact (struct_write hp he (hsub _ htlX) (show Within (tl + 8, 64 / 8) (tl, metaBytes) by
            simp only [Within]; rw [eT]; unfold metaBytes; omega)).1
        · exact (struct_write hp he (hsub _ hhdX) (show Within (hd, 64 / 8) (hd, metaBytes) by
            simp only [Within]; unfold metaBytes; omega)).1)
      (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with ((rfl | rfl) | rfl) | rfl
        · exact (struct_write hp he hgH (wG (by rw [e8]; omega) (by rw [e8]; omega))).2
        · exact (struct_write hp he hgH (wG (Nat.le_refl _) (by omega))).2
        · exact (struct_write hp he (hsub _ htlX) (show Within (tl + 8, 64 / 8) (tl, metaBytes) by
            simp only [Within]; rw [eT]; unfold metaBytes; omega)).2
        · exact (struct_write hp he (hsub _ hhdX) (show Within (hd, 64 / 8) (hd, metaBytes) by
            simp only [Within]; unfold metaBytes; omega)).2)
    obtain ⟨o, x13, hret, hst, ho0, ho2⟩ := ret13 hp he hmQ ((hk.trans k50).trans k51)
      (by rw [f4]; exact h4')
    refine ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s50
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s51 x13)).mono
      (by omega), hret, hst ▸ hmQ.mem, by rw [ho0, f0', e0], by rw [ho2, f2, e2], hst ▸ hmQ.kept⟩

/-! ## `step_seq`'s reset of `unmap_seq` (blocks 61, 60) -/

/-- A store into the context's counters keeps `MidMem`. -/
theorem MidMem.scratch {X : HeapState} {mm : KernelData} (hm : MidMem c X mm) {off : Nat}
    (h1 : 0x1d0 ≤ off) {n : Nat} (h2 : off + n / 8 ≤ 0x398) (val : BitVec n) :
    MidMem c X (memStore mm (ctxAddr + BitVec.ofNat 64 off) val) := by
  have ea : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [ctxAddr_toNat]; omega)
  have hw : Within (ctxAddr + BitVec.ofNat 64 off, n / 8) (ctxAddr, ctxSize) := by
    simp only [Within]; rw [ea]; unfold ctxSize; omega
  exact hm.store hp he hm.lay val (hm.mem.ctxScratch hm.lay hm.inj h1 h2 val) (ctx_in_foot c.H c.fileStack)
    hw (by rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega)
    (NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (ctx_apart_slots hp he))

omit he in
theorem ctxScratch_writable {X : HeapState} {mm : KernelData} (hm : MidMem c X mm) {off w : Nat}
    (h2 : off + w ≤ 0x3a0) : Writable image.code mm (ctxAddr + BitVec.ofNat 64 off) w := by
  have ea : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [ctxAddr_toNat]; omega)
  rw [← hp.codeOk]
  exact hm.mem.ctxRW.2.sub (by rw [ea]; omega) (by rw [ea]; unfold ctxSize; omega)

omit hp he in
theorem ctxScratch_readable {X : HeapState} {mm : KernelData} (hm : MidMem c X mm) {off w : Nat}
    (h2 : off + w ≤ 0x3a0) : Readable mm (ctxAddr + BitVec.ofNat 64 off) w := by
  have ea : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [ctxAddr_toNat]; omega)
  exact hm.mem.ctxRW.1.sub (by rw [ea]; omega) (by rw [ea]; unfold ctxSize; omega)

/-- `g` in the heap after `unring`: same shape, so its word and group are where they were. -/
theorem g_unring : ∃ g' ∈ (unring c.H c.g).metas, SameShape c.g g' := by
  obtain ⟨Φ, hΦ, hmet, -⟩ := unring_facts he.wf hp.hg
  exact ⟨Φ c.g, by rw [hmet]; exact List.mem_map_of_mem hp.hg, hΦ c.g⟩

omit he in
/-- **The mapped `free_group`** (blocks 45, 46, the reset 59–62 when `seq` wraps, then
`record_seq` and `free_meta`). -/
theorem mapped_tail (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hmap : c.g.maplen ≠ 0) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) :
    ∃ o, ExecWithin image 160 (atBlock 45 Fn.nontrivial_free.b45 v mm) o ∧ ntfSpec.post c o := by
  have depth : c.fileDepth = c.stackLen := by
    simp [NtfCtx.fileDepth, NtfCtx.stackLen, Free.ntfWriteDepth, ntfScratch, hmap]
  have window : c.fileStack = c.stack := by simp [NtfCtx.fileStack, NtfCtx.stack, depth]
  have pre : Mallocng.NtfPre c c.call.args c.call.mem :=
    ⟨hp.holds, hp.inj, hp.inv, hp.hg, hp.rdi, hp.rsi, hp.idxLe, hp.availClear,
      hp.freedClear, hp.transit, depth ▸ hp.stackLow, hp.stackHigh, window ▸ hp.stackRW,
      hp.retOk, hp.codeOk, window ▸ hp.stackFields, window ▸ hp.stackCtx,
      window ▸ hp.stackRegions, hp.rspAlign⟩
  obtain ⟨o, run, ret, H', mi, rel, mem, r0, r2, kept⟩ :=
    Ntf.mapped_tail pre (Ntf.Entry.of pre) hall hmap
      ⟨hm.lay, hm.mem, hm.inj, window ▸ hm.kept, hm.push, hm.ret⟩ hk h3 h4 h23 h0
  exact ⟨o, run, ret, H', mi, rel, mem, r0, r2, window.symm ▸ kept⟩

end Mid

end ProvableZdr.Mallocng.Ntf.FileFrame
