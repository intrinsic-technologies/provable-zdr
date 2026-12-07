import ProvableZdr.Mallocng.NtfRelease
import ProvableZdr.Mallocng.NtfRelFacts

/-!
# `nontrivial_free`: composing the release runs

The block lemmas of `NtfRelease` chained into runs: the return (block 13), `free_meta`'s zeroing
and queueing (50, 51, 66), the mapped and nested `free_group` tails, the `dequeue` segments and
the `okay_to_free` dispatch. The memory side of every run is carried by `MidMem`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

namespace Ntf

/-! ## The last used slot -/

theorem allMask_bit (g : Meta) {i : Nat} (hi : i ≤ g.lastIdx) (hl : g.lastIdx < 32) :
    (allMask32 g).getLsbD i = true := by
  have h := actMask_key g.lastIdx hl
  have he : allMask32 g = (2 : BitVec 32) <<< g.lastIdx - 1 := rfl
  rw [he, BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  simp; omega

theorem selfMask_bit {idx i : Nat} (hidx : idx < 32) : (selfMask idx).getLsbD i = decide (i = idx) := by
  unfold selfMask
  have : ∀ k, k < 32 → ∀ j, j < 32 → ((1 : BitVec 32) <<< k).getLsbD j = decide (j = k) := by decide
  by_cases hj : i < 32
  · exact this idx hidx i hj
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

/-- When `self + (freed | avail)` fills every slot, every slot but `idx` is free or available. -/
theorem free_of_hall {g : Meta} {idx : Nat} (hidx : idx < 32) (hl : g.lastIdx < 32)
    (hav : g.avail.getLsbD idx = false) (hfr : g.freed.getLsbD idx = false)
    (hall : selfMask idx + (g.freed ||| g.avail) = allMask32 g) {i : Nat} (hi : i ≤ g.lastIdx)
    (hne : i ≠ idx) : (g.freed ||| g.avail).getLsbD i = true := by
  have hand : selfMask idx &&& (g.freed ||| g.avail) = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, selfMask_bit hidx]
    by_cases hji : j = idx
    · subst hji; simp [hav, hfr]
    · simp [hji]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand] at hall
  have := congrArg (fun x => x.getLsbD i) hall
  simp only [BitVec.getLsbD_or, selfMask_bit hidx, allMask_bit g hi hl] at this
  simpa [hne] using this

/-- **No `Slot` of `g` is left** when its last used slot is in transit. -/
theorem noSlots_of_hall {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
    {idx : Nat} (hidx : idx ≤ g.lastIdx) (hav : g.avail.getLsbD idx = false)
    (hfr : g.freed.getLsbD idx = false) (htr : ∀ s ∈ H.slots, s.owner = g.addr → s.idx ≠ idx)
    (hall : selfMask idx + (g.freed ||| g.avail) = allMask32 g) :
    ∀ s ∈ H.slots, s.owner ≠ g.addr := by
  intro s hs hso
  obtain ⟨x, hx, hxa, hgeo⟩ := hwf.slotOk s hs
  have hxg := hwf.layout.meta_unique hg hx (hxa.trans hso)
  subst hxg
  have hl := (hwf.metaOk x hx).1
  have hb := free_of_hall (by omega) hl hav hfr hall hgeo.idxLe (htr s hs hso)
  simp [BitVec.getLsbD_or, hgeo.availClear, hgeo.freedClear] at hb

theorem getLastD_eq_getD {L : List (BitVec 64)} (h : L ≠ []) : L.getLastD 0 = L.getD (L.length - 1) 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some,
    List.getLast_eq_getElem, getD_of_lt (by cases L with | nil => exact absurd rfl h | cons _ _ => simp)]

/-- The free ring's head links back to its tail. -/
theorem _root_.ProvableZdr.Mallocng.HeapWF.free_head_prev {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H) {f0 : FreeMeta}
    {fs : List FreeMeta} (hfr : H.frees = f0 :: fs) : f0.prev = H.freeAddrs.getLastD 0 := by
  have hlen : 0 < H.frees.length := by rw [hfr]; simp
  have := (hwf.freeLinked 0 hlen).1
  have hf0 : H.frees[0] = f0 := by simp [hfr]
  rw [hf0] at this
  rw [this, getLastD_eq_getD (by unfold HeapState.freeAddrs; rw [hfr]; simp)]
  congr 1
  unfold HeapState.freeAddrs; simp only [List.length_map]; rw [hfr]; simp

theorem ctx_off_add (off k : Nat) (h : off + k < 2 ^ 64) :
    ctxAddr + BitVec.ofNat 64 off + BitVec.ofNat 64 k = ctxAddr + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ctx_off_ne {a b : Nat} (ha : a < 0x3a0) (hb : b < 0x3a0) (hne : a ≠ b) :
    ctxAddr + BitVec.ofNat 64 a ≠ ctxAddr + BitVec.ofNat 64 b := by
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_add_small (by rw [ctxAddr_toNat]; omega), toNat_add_small (by rw [ctxAddr_toNat]; omega)]
    at this
  omega


theorem word_mask (w : BitVec 64) :
    w &&& 18446744073709547520 = BitVec.ofNat 64 (w.toNat / 4096 * 4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (18446744073709547520 : BitVec 64) = 0xfffffffffffff000 from rfl,
    GetMeta.pageMask_toNat, BitVec.toNat_ofNat]
  have := w.isLt
  omega


/-! ## The memory in the middle of a run -/

/-- Memory `mm` in the middle of a run of `nontrivial_free` on context `c`, with heap `X`: the
heap is laid out and realised, the writes stay in the stack and `H.footprint`, and the pushed
RBX and the return address are intact. -/
structure MidMem (c : NtfCtx) (X : HeapState) (mm : KernelData) : Prop where
  lay : HeapLayout c.E X
  mem : HeapMem c.E mm X
  inj : AllInjective mm
  kept : KeptBytes c.call.mem mm (c.stack :: c.H.footprint)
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
    (hmemY : HeapMem c.E (memStore mm x val) Y) {r : Range} (hr : r ∈ c.stack :: c.H.footprint)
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
  have rS : Readable c.call.mem c.stack.1 c.stack.2 := hp.stackRW.1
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
    (hW : ∀ w ∈ W, ∃ r ∈ c.stack :: c.H.footprint, r.1.toNat ≤ w.1.toNat ∧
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
    (∃ r ∈ c.stack :: c.H.footprint, r.1.toNat ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ r.1.toNat + r.2 ∧ r.1.toNat + r.2 ≤ Memory.userLimit) ∧
      NumDisjoint w (c.call.rsp - 8, 16) :=
  ⟨⟨(a, metaBytes), struct_in_foot ha c.stack, hw.1, hw.2, he.wf.layout.struct_low ha⟩,
    NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (struct_apart_slots hp he ha)⟩

/-- A write inside the context meets the conditions of `MidMem.writes`. -/
theorem ctx_write {w : Range} (hw : Within w (ctxAddr, ctxSize)) :
    (∃ r ∈ c.stack :: c.H.footprint, r.1.toNat ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ r.1.toNat + r.2 ∧ r.1.toNat + r.2 ≤ Memory.userLimit) ∧
      NumDisjoint w (c.call.rsp - 8, 16) :=
  ⟨⟨(ctxAddr, ctxSize), ctx_in_foot c.H c.stack, hw.1, hw.2,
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
      KeptBytes c.call.mem o.store (c.stack :: c.H.footprint) := by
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
    (struct_in_foot hgH c.stack) (wG (by rw [e32]; omega) (by rw [e32]; omega))
    (he.wf.layout.struct_low hgH)
    (NumDisjoint.within (wG (by rw [e32]; omega) (by rw [e32]; omega)) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (struct_apart_slots hp he hgH))
  have hm2 := hm1.store hp he hl (0 : BitVec 128)
    (hm1.mem.storeUnused hl hm1.inj hiss hnot _ (Nat.le_refl _) (by unfold metaBytes; omega))
    (struct_in_foot hgH c.stack) (wG (Nat.le_refl _) (by omega)) (he.wf.layout.struct_low hgH)
    (NumDisjoint.within (wG (Nat.le_refl _) (by omega)) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (struct_apart_slots hp he hgH))
  have hm3 := hm2.store hp he hl (0 : BitVec 128)
    (hm2.mem.storeUnused hl hm2.inj hiss hnot _ (by rw [e16]; omega) (by rw [e16]; unfold metaBytes; omega))
    (struct_in_foot hgH c.stack) (wG (by rw [e16]; omega) (by rw [e16]; omega))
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
    rw [hh0, if_pos rfl] at s50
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
    rw [hhH, if_neg hne0] at s50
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
  exact hm.store hp he hm.lay val (hm.mem.ctxScratch hm.lay hm.inj h1 h2 val) (ctx_in_foot c.H c.stack)
    hw (by rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega)
    (NumDisjoint.within hw ⟨Nat.le_refl _, Nat.le_refl _⟩ (ctx_apart_slots hp he))

theorem ctxScratch_writable {X : HeapState} {mm : KernelData} (hm : MidMem c X mm) {off w : Nat}
    (h2 : off + w ≤ 0x3a0) : Writable image.code mm (ctxAddr + BitVec.ofNat 64 off) w := by
  have ea : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [ctxAddr_toNat]; omega)
  rw [← hp.codeOk]
  exact hm.mem.ctxRW.2.sub (by rw [ea]; omega) (by rw [ea]; unfold ctxSize; omega)

theorem ctxScratch_readable {X : HeapState} {mm : KernelData} (hm : MidMem c X mm) {off w : Nat}
    (h2 : off + w ≤ 0x3a0) : Readable mm (ctxAddr + BitVec.ofNat 64 off) w := by
  have ea : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [ctxAddr_toNat]; omega)
  exact hm.mem.ctxRW.1.sub (by rw [ea]; omega) (by rw [ea]; unfold ctxSize; omega)

/-- **The reset loop**, with `r` passes of two bytes left. -/
theorem reset_loop {X : HeapState} (r : Nat) (hr : r ≤ 16) {mm : KernelData} (hm : MidMem c X mm)
    {v : Regs} (h2 : Value.get 64 v[2] = ctxAddr + BitVec.ofNat 64 (0x350 + (32 - 2 * r)))
    (h1 : Value.get 64 v[1] = ctxAddr + BitVec.ofNat 64 0x350 + 32) :
    ∃ v' mm', StepsLe image (5 * r + 2) (atBlock 61 Fn.nontrivial_free.b61 v mm)
        (atBlock 62 Fn.nontrivial_free.b62 v' mm') ∧ MidMem c X mm' ∧ NKeep v v' ∧
      v'[0] = v[0] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[23] = v[23] := by
  have hq : ctxAddr + BitVec.ofNat 64 0x350 + 32 = ctxAddr + BitVec.ofNat 64 0x370 :=
    ctx_off_add 0x350 32 (by decide)
  rw [hq] at h1
  induction r generalizing v mm with
  | zero =>
    obtain ⟨v', s61, k61, e0, -, -, e3, e4, e23⟩ := b61_step v mm h2 h1
    rw [ite_eq_left_iff.2 (fun h => absurd rfl h)] at s61
    exact ⟨v', mm, (StepsLe.blockAt (n := 2) func_nontrivial_free s61 (by decide)).mono (by omega),
      hm, k61, e0, e3, e4, e23⟩
  | succ r ih =>
    have hoff : 0x350 + (32 - 2 * (r + 1)) + 1 < 0x3a0 := by omega
    have hne : ctxAddr + BitVec.ofNat 64 (0x350 + (32 - 2 * (r + 1))) ≠ ctxAddr + BitVec.ofNat 64 0x370 :=
      ctx_off_ne (by omega) (by decide) (by omega)
    obtain ⟨v', s61, k61, e0, e1, e2, e3, e4, e23⟩ := b61_step v mm h2 h1
    rw [if_neg hne] at s61
    have hp1 : ctxAddr + BitVec.ofNat 64 (0x350 + (32 - 2 * (r + 1))) + 1 =
        ctxAddr + BitVec.ofNat 64 (0x350 + (32 - 2 * (r + 1)) + 1) :=
      ctx_off_add _ 1 (by omega)
    have hm1 := hm.scratch hp he (off := 0x350 + (32 - 2 * (r + 1))) (by omega) (by omega)
      (0 : BitVec 8)
    have hm2 := hm1.scratch hp he (off := 0x350 + (32 - 2 * (r + 1)) + 1) (by omega) (by omega)
      (0 : BitVec 8)
    rw [← hp1] at hm2
    obtain ⟨v'', s60, k60, f0, f1, f3, f4, f23, f2⟩ := b60_step v' mm (by rw [e2]; exact h2)
      (ctxScratch_writable hp he hm (by omega))
      (by rw [hp1]; exact ctxScratch_writable hp he hm1 (by omega))
    have hp2 : ctxAddr + BitVec.ofNat 64 (0x350 + (32 - 2 * (r + 1))) + 2 =
        ctxAddr + BitVec.ofNat 64 (0x350 + (32 - 2 * r)) := by
      refine (ctx_off_add _ 2 (by omega)).trans ?_
      congr 2; omega
    obtain ⟨w, mw, sw, hmw, kw, g0, g3, g4, g23⟩ := ih (by omega) hm2 (by rw [f2, hp2])
      (by rw [f1, e1]; exact h1)
    refine ⟨w, mw, ((StepsLe.blockAt (n := 2) func_nontrivial_free s61 (by decide)).trans
      ((StepsLe.blockAt (n := 3) func_nontrivial_free s60 (by decide)).trans sw)).mono (by omega),
      hmw, (k61.trans k60).trans kw, by rw [g0, f0, e0], by rw [g3, f3, e3], by rw [g4, f4, e4],
      by rw [g23, f23, e23]⟩

/-! ## The mapped `free_group` (blocks 45–49, 59–62) -/

/-- `g` in the heap after `unring`: same shape, so its word and group are where they were. -/
theorem g_unring : ∃ g' ∈ (unring c.H c.g).metas, SameShape c.g g' := by
  obtain ⟨Φ, hΦ, hmet, -⟩ := unring_facts he.wf hp.hg
  exact ⟨Φ c.g, by rw [hmet]; exact List.mem_map_of_mem hp.hg, hΦ c.g⟩

/-- The release's heap before `free_meta`, and its facts. -/
theorem release_ready (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g) :
    HeapWF c.E (dropMeta (unring c.H c.g) c.g) ∧
      (dropMeta (unring c.H c.g) c.g).Issued c.g.addr ∧
      c.g.addr ∉ (dropMeta (unring c.H c.g) c.g).metaAddrs ++ (dropMeta (unring c.H c.g) c.g).freeAddrs ∧
      (∀ a ∈ (dropMeta (unring c.H c.g) c.g).metaAddrs ++ (dropMeta (unring c.H c.g) c.g).freeAddrs,
        a ∈ c.H.metaAddrs ++ c.H.freeAddrs) := by
  have hwf := he.wf
  have hns := noSlots_of_hall hwf hp.hg hp.idxLe hp.availClear hp.freedClear hp.transit hall
  have k1 := (NtfKeeps.unring c.H c.g).trans (NtfKeeps.dropMeta (unring c.H c.g) c.g)
  exact ⟨hwf.release hp.hg hns,
    issued_keeps k1 (hwf.issued c.g.addr (List.mem_append_left _ (List.mem_map_of_mem hp.hg))),
    notin_release hwf.layout hp.hg, k1.addrs⟩

/-- **`record_seq`, the `mapinfo`, then `free_meta`** (blocks 47–49, then 50). -/
theorem seq_tail (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hmap : c.g.maplen ≠ 0) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) :
    ∃ o, ExecWithin image 50 (atBlock 47 Fn.nontrivial_free.b47 v mm) o ∧ ntfSpec.post c o := by
  have hsc : c.g.sc < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨hwfD, hissD, hnotD, hsubD⟩ := release_ready hp he hall
  obtain ⟨g', hg', hgs⟩ := g_unring hp he
  -- `record_seq`
  have hm1 := hm.scratch hp he (off := 0x390) (by decide) (by decide)
    (BitVec.setWidth 8 (Value.get 64 v[1]))
  obtain ⟨v1, s47, k47, e1, e2, e3, e4, -, -, -, -, -, e23, e0⟩ := b47_step v mm h0 hsc
    (ctxScratch_writable hp he hm (by decide))
  -- from block 49 on
  have tail49 : ∀ {mx : KernelData} {vx : Regs}, MidMem c (unring c.H c.g) mx → NKeep c.call.args vx →
      Value.get 64 vx[3] = c.g.addr → Value.get 64 vx[4] = c.call.rsp - 24 →
      Value.get 128 vx[23] = pairOf c.g.addr →
      ∃ o, ExecWithin image 30 (atBlock 49 Fn.nontrivial_free.b49 vx mx) o ∧ ntfSpec.post c o := by
    intro mx vx hmx hkx hx3 hx4 hx23
    have F := MetaFacts.of_fields fun f hf => hmx.mem.fields f (HeapState.mem_fields_meta hg' hf)
    have hw1 : Readable mx (c.g.addr + 32) 8 := hgs.addr ▸ F.word.1
    have hw2 : memLoad mx (c.g.addr + 32) 64 = g'.word := hgs.addr ▸ F.word.2
    have hg1 : Readable mx (c.g.addr + 16) 8 := hgs.addr ▸ F.group.1
    have hg2 : memLoad mx (c.g.addr + 16) 64 = g'.group := hgs.addr ▸ F.group.2
    obtain ⟨vy, s49, k49, f3, f4, f23, f0, f2⟩ := b49_step vx mx hx3 hw1 hw2 hg1 hg2
    have hmD : MidMem c (dropMeta (unring c.H c.g) c.g) mx :=
      ⟨hmx.lay.dropped _, hmx.mem.dropped _, hmx.inj, hmx.kept, hmx.push, hmx.ret⟩
    obtain ⟨o, x50, hret, hmemO, ho0, ho2, hkO⟩ := freeMeta_tail hp he hmD (hkx.trans k49)
      (by rw [f3]; exact hx3) (by rw [f4]; exact hx4) (by rw [f23]; exact hx23) hissD hnotD hsubD
      (fun f0 fs hfr => hwfD.free_head_prev hfr)
    refine ⟨o, (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s49 x50).mono
      (by omega), hret, _, _, NtfRel.releaseMapped hp.hg hall hmap, hmemO, ?_, ?_, hkO⟩
    · show Value.get 64 o.values[0] = c.g.group
      rw [ho0, f0, hgs.group]
    · show Value.get 64 o.values[2] = BitVec.ofNat 64 (c.g.maplen * 4096)
      rw [ho2, f2, hgs.word, word_mask]; rfl
  by_cases hb : 7 ≤ c.g.sc ∧ c.g.sc ≤ 38
  · rw [ite_eq_left_iff.2 (fun h => absurd hb h)] at s47
    have hm2 := hm1.scratch hp he (off := 0x350 + (c.g.sc - 7)) (by omega) (by omega)
      (BitVec.setWidth 8 (Value.get 64 v1[1]))
    obtain ⟨v2, s48, k48, f1, f3, f4, -, -, -, -, -, f23⟩ := b48_step v1 _ e0 (by omega) hb.1
      (ctxScratch_writable hp he hm1 (by omega))
    obtain ⟨o, x49, hpost⟩ := tail49 hm2 ((hk.trans k47).trans k48) (by rw [f3, e3]; exact h3)
      (by rw [f4, e4]; exact h4) (by rw [f23, e23]; exact h23)
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s47
      (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s48 x49)).mono
      (by omega), hpost⟩
  · rw [ite_eq_right_iff.2 (fun h => absurd h hb)] at s47
    obtain ⟨o, x49, hpost⟩ := tail49 hm1 (hk.trans k47) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e23]; exact h23)
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s47 x49).mono
      (by omega), hpost⟩

/-- **The mapped `free_group`** (blocks 45, 46, the reset 59–62 when `seq` wraps, then
`record_seq` and `free_meta`). -/
theorem mapped_tail (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hmap : c.g.maplen ≠ 0) {mm : KernelData} (hm : MidMem c (unring c.H c.g) mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) :
    ∃ o, ExecWithin image 160 (atBlock 45 Fn.nontrivial_free.b45 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨g', hg', hgs⟩ := g_unring hp he
  have F := MetaFacts.of_fields fun f hf => hm.mem.fields f (HeapState.mem_fields_meta hg' hf)
  have hw1 : Readable mm (c.g.addr + 32) 8 := hgs.addr ▸ F.word.1
  have hw2 : memLoad mm (c.g.addr + 32) 64 = c.g.word := hgs.word ▸ hgs.addr ▸ F.word.2
  obtain ⟨v1, s45, k45, e0, e1, e2, e3, e4, -, -, -, -, -, e23⟩ := b45_step v mm h3 hw1 hw2
  rw [ite_eq_right (show ¬ c.g.word.toNat / 4096 = 0 from hmap)] at s45
  obtain ⟨v2, s46, k46, f0, f3, f4, -, -, -, -, -, f23⟩ := b46_step v1 mm
    (ctxScratch_readable hp he hm (by decide)) rfl
  by_cases hs : memLoad mm (ctxAddr + BitVec.ofNat 64 0x390) 8 = 255
  · rw [ite_eq_left hs] at s46
    obtain ⟨v3, s59, k59, g0, g3, g4, g23, g1, g2⟩ := b59_step v2 mm
    obtain ⟨v4, m4, sl, hm4, kl, l0, l3, l4, l23⟩ := reset_loop hp he 16 (Nat.le_refl _) hm
      (by rw [g2]) g1
    obtain ⟨v5, s62, k62, i0, -, i3, i4, i23, -⟩ := b62_step v4 m4
    obtain ⟨o, x47, hpost⟩ := seq_tail hp he hall hmap hm4
      (((((hk.trans k45).trans k46).trans k59).trans kl).trans k62)
      (by rw [i3, l3, g3, f3, e3]; exact h3) (by rw [i4, l4, g4, f4, e4]; exact h4)
      (by rw [i23, l23, g23, f23, e23]; exact h23) (by rw [i0, l0, g0, f0, e0]; exact h0)
    refine ⟨o, (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s45
      (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s46
        (ExecWithin.step func_nontrivial_free (N := 3) (by decide) (by decide) s59
          (sl.exec (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s62
            x47))))).mono (by omega), hpost⟩
  · rw [ite_eq_right hs] at s46
    obtain ⟨o, x47, hpost⟩ := seq_tail hp he hall hmap hm ((hk.trans k45).trans k46)
      (by rw [f3, e3]; exact h3) (by rw [f4, e4]; exact h4) (by rw [f23, e23]; exact h23)
      (by rw [f0, e0]; exact h0)
    refine ⟨o, (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s45
      (ExecWithin.step func_nontrivial_free (N := 6) (by decide) (by decide) s46 x47)).mono
      (by omega), hpost⟩

end Mid

end Ntf

end ProvableZdr.Mallocng
