import ProvableZdr.Mallocng.AllocMeta.HeldAreas
import ProvableZdr.Mallocng.AllocMeta.Blocks
import ProvableZdr.Mallocng.AllocMeta.Spec
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Mallocng.AllocMeta.CtxMem

/-!
# `__malloc_alloc_meta`: the frame, the prologue and the epilogue

`alloc_meta` pushes R12, RBP and RBX and opens a 16-byte frame (RSP 40 below the entry's). Every
path keeps the frame (`AmFrame`): R13–R15 and the saved controls are the entry's, the three pushed
words and the return address are in place. The epilogue (`b5`) then returns RBX with the entry's
callee-saved registers (`am_return`).
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call CalleeSavedKept savedControls savedControls_of_eq AllInjective NumDisjoint
  ExecWithin ExecWithin.doneAt ExecWithin.step KeptBytes load_store_apart)

/-- **`alloc_meta`'s frame** at `v`, `z`: RSP 40 below the entry's, R13–R15 and the saved
controls the entry's, the pushed RBX, RBP, R12 at `rsp - 24`, `- 16`, `- 8` and the return
address at `rsp`. -/
structure AmFrame (c : Call) (v : Regs) (z : KernelData) : Prop where
  rsp : word v 4 = c.rsp - 40
  r13 : word v 13 = word c.args 13
  r14 : word v 14 = word c.args 14
  r15 : word v 15 = word c.args 15
  ctl : savedControls v = savedControls c.args
  rbx : Readable z (c.rsp - 24) 8 ∧ memLoad z (c.rsp - 24) 64 = word c.args 3
  rbp : Readable z (c.rsp - 16) 8 ∧ memLoad z (c.rsp - 16) 64 = word c.args 5
  r12 : Readable z (c.rsp - 8) 8 ∧ memLoad z (c.rsp - 8) 64 = word c.args 12
  ret : Readable z c.rsp 8 ∧ memLoad z c.rsp 64 = c.ret
  low : c.ret.toNat < Memory.userLimit

theorem rsp40 (x : BitVec 64) : x - 40 + 16 = x - 24 := by bv_omega
theorem rsp40' (x : BitVec 64) : x - 40 + 24 = x - 16 := by bv_omega
theorem rsp40'' (x : BitVec 64) : x - 40 + 32 = x - 8 := by bv_omega
theorem rsp40''' (x : BitVec 64) : x - 40 + 40 = x := by bv_omega
theorem rsp40'''' (x : BitVec 64) : x - 40 + 48 = x + 8 := by bv_omega

/-- **The epilogue** returns RBX with the entry's callee-saved registers, the store as it is. -/
theorem am_return {c : Call} {v : Regs} {z : KernelData} (h : AmFrame c v z) :
    ∃ o, ExecWithin image 6 (blk 5 Fn.__malloc_alloc_meta.b5 v z []) o ∧ c.Returns o ∧
      o.store = z ∧ word o.values 0 = word v 3 := by
  have a16 : word v 4 + 16 = c.rsp - 24 := by rw [h.rsp, rsp40]
  have a24 : word v 4 + 24 = c.rsp - 16 := by rw [h.rsp, rsp40']
  have a32 : word v 4 + 32 = c.rsp - 8 := by rw [h.rsp, rsp40'']
  have a40 : word v 4 + 40 = c.rsp := by rw [h.rsp, rsp40''']
  obtain ⟨o, step, store, tag, o0, o3, o4, o5, o12, keep⟩ := b5_done v z
    (by rw [a16]; exact h.rbx.1) (by rw [a24]; exact h.rbp.1) (by rw [a32]; exact h.r12.1)
    (by rw [a40]; exact h.ret.1) (by rw [a40, h.ret.2]; exact h.low)
  have k (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) (h5 : i ≠ 5)
      (h12 : i ≠ 12) : word o.values i hi = word v i hi :=
    congrArg (Value.get 64) (keep i hi h0 h3 h4 h5 h12)
  refine ⟨o, ExecWithin.doneAt func_am step (by decide), ⟨?_, ?_, ?_⟩, store, o0⟩
  · rw [tag, a40, h.ret.2]
  · rw [o4, h.rsp, rsp40'''']
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [o3, a16, h.rbx.2]
    · rw [o5, a24, h.rbp.2]
    · rw [o12, a32, h.r12.2]
    · rw [k 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.r13]
    · rw [k 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.r14]
    · rw [k 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.r15]
    · refine Eq.trans ?_ h.ctl
      exact savedControls_of_eq (congrArg (Value.get 64) (keep 53 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)))
        (by rw [keep 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])

/-! ## The stack window -/

/-- Bytes `rsp - k`, `n` long, of the 256-byte window below RSP. -/
theorem win {c : HeapCall} {m : KernelData}
    (st : amDepth ≤ c.call.rsp.toNat ∧ Readable m (amScratchBase c) amDepth ∧
      Writable c.E.code m (amScratchBase c) amDepth) {k n : Nat} (hn : n ≤ k) (hk : k ≤ 256) :
    Readable m (c.call.rsp - BitVec.ofNat 64 k) n ∧
      Writable c.E.code m (c.call.rsp - BitVec.ofNat 64 k) n := by
  have e1 : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by unfold amDepth at st; exact st.1)
  have e2 : (c.call.rsp - BitVec.ofNat 64 k).toNat = c.call.rsp.toNat - k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by unfold amDepth at st; omega)
  have hs := st.1
  unfold amDepth at hs
  refine ⟨st.2.1.sub ?_ ?_, st.2.2.sub ?_ ?_⟩
  all_goals (try simp only [amDepth])
  all_goals omega


theorem sub8 (x : BitVec 64) : x - 8 = x - BitVec.ofNat 64 8 := rfl
theorem sub16 (x : BitVec 64) : x - 8 - 8 = x - BitVec.ofNat 64 16 := by bv_omega
theorem sub24 (x : BitVec 64) : x - 8 - 8 - 8 = x - BitVec.ofNat 64 24 := by bv_omega

/-- **The prologue**: the three pushes, the frame, the `init_done` test. The pushes write the 24
bytes below RSP. -/
theorem am_prologue {c : HeapCall} (pre : AmPre c c.call.args c.call.mem)
    (s : List (Frame KernelData)) :
    ∃ v, (blk 0 Fn.__malloc_alloc_meta.b0 c.call.args c.call.mem s).blockStep image =
        .next (if memLoad c.call.mem (ctxAddr + 8) 32 = 0 then
            blk 6 Fn.__malloc_alloc_meta.b6 v (push3 c.call.mem c.call.args) s
          else blk 1 Fn.__malloc_alloc_meta.b1 v (push3 c.call.mem c.call.args) s) ∧
      AmFrame c.call v (push3 c.call.mem c.call.args) ∧
      KeptBytes c.call.mem (push3 c.call.mem c.call.args) [(c.call.rsp - BitVec.ofNat 64 24, 24)] ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 4 → i ≠ 19 → v[i] = c.call.args[i]) := by
  have st := pre.stack
  have inj := pre.inj
  obtain ⟨⟨r1, w1⟩, ⟨r2, w2⟩, ⟨r3, w3⟩⟩ :
      (Readable c.call.mem (c.call.rsp - BitVec.ofNat 64 8) 8 ∧
        Writable c.E.code c.call.mem (c.call.rsp - BitVec.ofNat 64 8) 8) ∧
      (Readable c.call.mem (c.call.rsp - BitVec.ofNat 64 16) 8 ∧
        Writable c.E.code c.call.mem (c.call.rsp - BitVec.ofNat 64 16) 8) ∧
      (Readable c.call.mem (c.call.rsp - BitVec.ofNat 64 24) 8 ∧
        Writable c.E.code c.call.mem (c.call.rsp - BitVec.ofNat 64 24) 8) :=
    ⟨win st (by decide) (by decide), win st (by decide) (by decide), win st (by decide) (by decide)⟩
  rw [pre.code] at w1 w2 w3
  have hs := st.1
  unfold amDepth at hs
  have t8 : (c.call.rsp - BitVec.ofNat 64 8).toNat = c.call.rsp.toNat - 8 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t16 : (c.call.rsp - BitVec.ofNat 64 16).toNat = c.call.rsp.toNat - 16 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have lowR := pre.ret.1.1
  have hm := pre.inv.2.1
  have rctx : Readable c.call.mem ctxAddr ctxSize := hm.ctxRW.1
  have c0 := ctxAddr_toNat
  have e8 : (ctxAddr + 8 : BitVec 64).toNat = 4289544 := rfl
  have r8 : Readable c.call.mem (ctxAddr + 8) 4 :=
    rctx.sub (by rw [e8, c0]; omega) (by rw [e8, c0]; unfold ctxSize; omega)
  obtain ⟨v, step, v4, keep⟩ := b0_step c.call.args c.call.mem s w1 w2 w3 r8
  have kb : KeptBytes c.call.mem (push3 c.call.mem c.call.args) [(c.call.rsp - BitVec.ofNat 64 24, 24)] := by
    refine (((KeptBytes.refl c.call.mem _).extend (KeptBytes.store _ _ _) (List.mem_singleton_self _)
      ?_ ?_ ?_).extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) ?_ ?_ ?_).extend
      (KeptBytes.store _ _ _) (List.mem_singleton_self _) ?_ ?_ ?_ <;>
      first
      | (change _ ≤ (c.call.rsp - BitVec.ofNat 64 8).toNat; omega)
      | (change (c.call.rsp - BitVec.ofNat 64 8).toNat + 8 ≤ _; omega)
      | (change _ ≤ (c.call.rsp - BitVec.ofNat 64 16).toNat; omega)
      | (change (c.call.rsp - BitVec.ofNat 64 16).toNat + 8 ≤ _; omega)
      | (change _ ≤ (c.call.rsp - BitVec.ofNat 64 24).toNat; omega)
      | (change (c.call.rsp - BitVec.ofNat 64 24).toNat + 8 ≤ _; omega)
      | (simp only [t24]; omega)
  have ld (a : BitVec 64) (n : Nat) (hlow : a.toNat + n / 8 ≤ Memory.userLimit)
      (hap : NumDisjoint (a, n / 8) (c.call.rsp - BitVec.ofNat 64 24, 24)) :
      memLoad (push3 c.call.mem c.call.args) a n = memLoad c.call.mem a n :=
    kb.load_disj inj hlow fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact ⟨by simp only [t24]; omega, hap⟩
  have scr := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).1
  simp only [NumDisjoint, tb, amDepth, ctxSize, c0] at scr
  have ctx8 : memLoad (push3 c.call.mem c.call.args) (ctxAddr + 8) 32 = memLoad c.call.mem (ctxAddr + 8) 32 :=
    ld _ 32 (by rw [e8]; unfold Memory.userLimit; omega)
      (by simp only [NumDisjoint, t24]; rw [e8]; omega)
  rw [ctx8] at step
  have g (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h4 : i ≠ 4) (h19 : i ≠ 19) :
      word v i hi = word c.call.args i hi := congrArg (Value.get 64) (keep i hi h0 h4 h19)
  -- the three pushed words
  have W2 : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 12))
      (c.call.rsp - 16) 8 := w2.memStore _ _
  have W3 : Writable image.code (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 12))
      (c.call.rsp - 16) (word c.call.args 5)) (c.call.rsp - 24) 8 := (w3.memStore _ _).memStore _ _
  have inj1 : AllInjective (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 12)) :=
    inj.of_space (space_memStore _ _ _)
  have inj2 : AllInjective (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 12))
      (c.call.rsp - 16) (word c.call.args 5)) := inj1.of_space (space_memStore _ _ _)
  refine ⟨v, step, ⟨?_, g 13 (by decide) (by decide) (by decide) (by decide),
    g 14 (by decide) (by decide) (by decide) (by decide), g 15 (by decide) (by decide) (by decide) (by decide),
    ?_, ⟨kb.readable r3, ?_⟩, ⟨kb.readable r2, ?_⟩, ⟨kb.readable r1, ?_⟩,
    ⟨kb.readable pre.ret.1, ?_⟩, pre.ret.2⟩, kb, keep⟩
  · exact v4
  · exact savedControls_of_eq (congrArg (Value.get 64) (keep 53 (by decide) (by decide) (by decide) (by decide)))
      (by rw [keep 39 (by decide) (by decide) (by decide) (by decide)])
  · exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ W3
  · show memLoad (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 12)) (c.call.rsp - 16) (word c.call.args 5)) (c.call.rsp - 24) (word c.call.args 3)) (c.call.rsp - 16) 64 = _
    rw [load_store_apart (a := c.call.rsp - 16) (b := c.call.rsp - 24) (n := 64) (k := 64) inj2
      rfl (by change (c.call.rsp - BitVec.ofNat 64 16).toNat + 8 ≤ _; omega)
      (by change (c.call.rsp - BitVec.ofNat 64 24).toNat + 8 ≤ _; omega)
      (by change NumDisjoint (c.call.rsp - BitVec.ofNat 64 16, 8) (c.call.rsp - BitVec.ofNat 64 24, 8)
          simp only [NumDisjoint, t16, t24]; omega)]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ W2
  · show memLoad (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 12)) (c.call.rsp - 16) (word c.call.args 5)) (c.call.rsp - 24) (word c.call.args 3)) (c.call.rsp - 8) 64 = _
    rw [load_store_apart (a := c.call.rsp - 8) (b := c.call.rsp - 24) (n := 64) (k := 64) inj2
      rfl (by change (c.call.rsp - BitVec.ofNat 64 8).toNat + 8 ≤ _; omega)
      (by change (c.call.rsp - BitVec.ofNat 64 24).toNat + 8 ≤ _; omega)
      (by change NumDisjoint (c.call.rsp - BitVec.ofNat 64 8, 8) (c.call.rsp - BitVec.ofNat 64 24, 8)
          simp only [NumDisjoint, t8, t24]; omega),
      load_store_apart (a := c.call.rsp - 8) (b := c.call.rsp - 16) (n := 64) (k := 64) inj1
      rfl (by change (c.call.rsp - BitVec.ofNat 64 8).toNat + 8 ≤ _; omega)
      (by change (c.call.rsp - BitVec.ofNat 64 16).toNat + 8 ≤ _; omega)
      (by change NumDisjoint (c.call.rsp - BitVec.ofNat 64 8, 8) (c.call.rsp - BitVec.ofNat 64 16, 8)
          simp only [NumDisjoint, t8, t16]; omega)]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ w1
  · rw [ld _ 64 (by omega) (by simp only [NumDisjoint, t24]; omega)]; rfl


/-! ## Moving the frame -/

/-- The frame survives a register update keeping RSP, R13–R15, MXCSR and FS. -/
theorem AmFrame.regs {c : Call} {v v' : Regs} {z : KernelData} (h : AmFrame c v z)
    (e4 : v'[4] = v[4]) (e13 : v'[13] = v[13]) (e14 : v'[14] = v[14]) (e15 : v'[15] = v[15])
    (e39 : v'[39] = v[39]) (e53 : v'[53] = v[53]) : AmFrame c v' z :=
  ⟨(congrArg (Value.get 64) e4).trans h.rsp, (congrArg (Value.get 64) e13).trans h.r13,
    (congrArg (Value.get 64) e14).trans h.r14, (congrArg (Value.get 64) e15).trans h.r15,
    (savedControls_of_eq (congrArg (Value.get 64) e53) (by rw [e39])).trans h.ctl,
    h.rbx, h.rbp, h.r12, h.ret, h.low⟩

/-- The frame survives stores apart from its 32 bytes at `rsp - 24`. -/
theorem AmFrame.kept {c : Call} {v : Regs} {z z' : KernelData} {W : List ProvableZdr.Llama2c.Range}
    (h : AmFrame c v z) (kb : KeptBytes z z' W) (inj : AllInjective z)
    (hs : 24 ≤ c.rsp.toNat)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (c.rsp - BitVec.ofNat 64 24, 32) w) :
    AmFrame c v z' := by
  have t24 : (c.rsp - BitVec.ofNat 64 24).toNat = c.rsp.toNat - 24 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t16 : (c.rsp - BitVec.ofNat 64 16).toNat = c.rsp.toNat - 16 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t8 : (c.rsp - BitVec.ofNat 64 8).toNat = c.rsp.toNat - 8 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have lowR := h.ret.1.1
  have ld {a : BitVec 64} (lo : c.rsp.toNat - 24 ≤ a.toNat) (hi : a.toNat + 8 ≤ c.rsp.toNat + 8)
      (low : a.toNat + 8 ≤ Memory.userLimit) : memLoad z' a 64 = memLoad z a 64 :=
    kb.load_disj inj low fun w hw => ⟨(hW w hw).1, by
      have := (hW w hw).2; simp only [NumDisjoint, t24] at this ⊢; omega⟩
  refine ⟨h.rsp, h.r13, h.r14, h.r15, h.ctl, ⟨kb.readable h.rbx.1, ?_⟩, ⟨kb.readable h.rbp.1, ?_⟩,
    ⟨kb.readable h.r12.1, ?_⟩, ⟨kb.readable h.ret.1, ?_⟩, h.low⟩
  · rw [ld (a := c.rsp - 24) (by change _ ≤ (c.rsp - BitVec.ofNat 64 24).toNat; omega)
      (by change (c.rsp - BitVec.ofNat 64 24).toNat + 8 ≤ _; omega) h.rbx.1.1]; exact h.rbx.2
  · rw [ld (a := c.rsp - 16) (by change _ ≤ (c.rsp - BitVec.ofNat 64 16).toNat; omega)
      (by change (c.rsp - BitVec.ofNat 64 16).toNat + 8 ≤ _; omega) h.rbp.1.1]; exact h.rbp.2
  · rw [ld (a := c.rsp - 8) (by change _ ≤ (c.rsp - BitVec.ofNat 64 8).toNat; omega)
      (by change (c.rsp - BitVec.ofNat 64 8).toNat + 8 ≤ _; omega) h.r12.1.1]; exact h.r12.2
  · rw [ld (a := c.rsp) (by omega) (by omega) lowR]; exact h.ret.2


/-! ## The state at block 1 -/

/-- **The state at block 1** (after the prologue, and after `get_random_secret` when it ran): the
frame; the heap `H₁` in memory, the entry's with `init_done = 1` (and a new secret if `init_done`
was 0); the stores so far in the context and the stack window. -/
structure AmMid (c : HeapCall) (H₁ : HeapState) (v : Regs) (z : KernelData) : Prop where
  frame : AmFrame c.call v z
  wf : HeapWF c.E H₁
  mem : HeapMem c.E z H₁
  data : HeapData c.E z H₁
  inj : AllInjective z
  kept : KeptBytes c.call.mem z [(ctxAddr, ctxSize), (amScratchBase c, amDepth)]
  init : H₁.ctx.initDone = 1
  rel : H₁ = c.H ∨ (c.H.ctx.initDone = 0 ∧
    ∃ sec, H₁ = { c.H with ctx := { c.H.ctx with secret := sec, initDone := 1 } })

theorem AmMid.same {c : HeapCall} {H₁ : HeapState} {v : Regs} {z : KernelData} (mid : AmMid c H₁ v z) :
    H₁.areas = c.H.areas ∧ H₁.metas = c.H.metas ∧ H₁.frees = c.H.frees ∧ H₁.rings = c.H.rings ∧
      H₁.slots = c.H.slots ∧ H₁.regions = c.H.regions ∧ H₁.dataBase = c.H.dataBase := by
  rcases mid.rel with rfl | ⟨-, sec, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Initializing the context never moves the entry's group regions or outstanding slots. -/
theorem AmMid.carryRange {c : HeapCall} {J v z w} (mid : AmMid c J v z)
    (src : AmRange c.H w) : AmRange J w := by
  rcases mid.rel with rfl | ⟨_,sec,rfl⟩
  · exact src
  · cases src with
    | group member kind part => exact .group member kind part
    | held issued unlisted part => exact .held issued unlisted part

/-- The prologue and initial secret stores preserve all old users and pending links. -/
theorem AmMid.bytes {c : HeapCall} {J v z} (mid : AmMid c J v z) (pre : AmPre c c.call.args c.call.mem) :
    AmBytes c.H c.call.mem z := by
  apply AmBytes.kept pre.inv.1 pre.inj mid.kept
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact pre.inv.2.1.ctxRW.1.1
    · obtain rfl := List.mem_singleton.mp h
      exact pre.stack.2.1.1
  · intro w hw u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact hw.apartCtx pre.inv.1
    · obtain rfl := List.mem_singleton.mp h
      obtain ⟨r,hr,inside⟩ := hw.region pre.inv.1
      exact NumDisjoint.within inside (show Within (amScratchBase c,amDepth) (amScratchBase c,amDepth+8) from
        ⟨Nat.le_refl _,by dsimp only; omega⟩) ((pre.scratchApart _ (by simp)).2.1 r hr)

/-- A store in a listed struct is separate from every protected byte, including
the links of any unlisted struct in the very same metadata page. -/
theorem listed_apart {E H w a} (wf : HeapWF E H) (hw : AmRange H w)
    (mem : a ∈ H.metaAddrs ++ H.freeAddrs) {u : ProvableZdr.Llama2c.Range} (part : Within u (a,metaBytes)) : NumDisjoint w u :=
  NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part
    (hw.apartSlot wf (wf.layout.areaSlot_of_issued mem) (fun _ _ absent eq => absent (eq ▸ mem)))

theorem AmMid.availCount {c H v z} (mid : AmMid c H v z) : H.ctx.availMetaCount = c.H.ctx.availMetaCount := by
  rcases mid.rel with rfl | ⟨_,sec,rfl⟩ <;> rfl

theorem AmMid.spent {c : HeapCall} {H₁ : HeapState} {v : Regs} {z : KernelData} (mid : AmMid c H₁ v z) :
    H₁.spent = c.H.spent := by
  rcases mid.rel with rfl | ⟨-, sec, rfl⟩ <;> rfl

/-- Bytes `off`, `n` long, of the context. -/
theorem ctx_rw {E : HeapEnv} {H : HeapState} {z : KernelData} (hm : HeapMem E z H) {off n : Nat}
    (h : off + n ≤ ctxSize) :
    Readable z (ctxAddr + BitVec.ofNat 64 off) n ∧ Writable E.code z (ctxAddr + BitVec.ofNat 64 off) n := by
  have c0 := ctxAddr_toNat
  have e : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [c0]; unfold ctxSize at h; omega)
  exact ⟨hm.ctxRW.1.sub (by rw [e]; omega) (by rw [e]; omega),
    hm.ctxRW.2.sub (by rw [e]; omega) (by rw [e]; omega)⟩

/-- An 8-byte context field's load. -/
theorem ctx_load {E : HeapEnv} {H : HeapState} {z : KernelData} (hm : HeapMem E z H) {off : Nat}
    {val : BitVec 64} (hf : HeapState.ctxField off 8 val ∈ H.ctxFields) :
    memLoad z (ctxAddr + BitVec.ofNat 64 off) 64 = val := by
  have hF : HeapState.ctxField off 8 val ∈ H.fields := by
    unfold HeapState.fields; simp only [List.mem_append, hf, true_or, or_true]
  have := (hm.fields _ hF).2
  simpa [HeapState.ctxField] using this


/-- A byte range inside a read-write heap region is readable and writable. -/
theorem region_rw {E : HeapEnv} {H : HeapState} {z : KernelData} (hm : HeapMem E z H) {r : Region}
    (hr : r ∈ H.regions) (hk : r.kind.isRW = true) {a : BitVec 64} {n : Nat} (hw : Within (a, n) r.range) :
    Readable z a n ∧ Writable E.code z a n := by
  obtain ⟨h1, h2⟩ := hw
  simp only [Region.range] at h1 h2
  exact ⟨(hm.rw r hr hk).1.sub h1 h2, (hm.rw r hr hk).2.sub h1 h2⟩

theorem within_refl (w : ProvableZdr.Llama2c.Range) : Within w w := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem within_ctx {off n : Nat} (h : off + n ≤ ctxSize) :
    Within (ctxAddr + BitVec.ofNat 64 off, n) (ctxAddr, ctxSize) := by
  have c0 := ctxAddr_toNat
  have e : (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off :=
    toNat_add_small (by rw [c0]; unfold ctxSize at h; omega)
  simp only [Within, e]; omega

/-- **Path (iii)**: `avail_meta_count > 0`: the next slot of the tail area, its 16 bytes cleared,
returned (`issueAvail`). -/
theorem issue_path {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ : HeapState}
    {v : Regs} {z : KernelData} (mid : AmMid c H₁ v z) (hcnt : 0 < H₁.ctx.availMetaCount) :
    ∃ o, ExecWithin image 20 (blk 13 Fn.__malloc_alloc_meta.b13 v z []) o ∧
      AmHeapPost c o (issueAvail H₁) := by
  obtain ⟨sA, sM, sF, sR, sS, sReg, sB⟩ := mid.same
  have hm := mid.mem
  have hwf := mid.wf
  have hc := hwf.availCount
  have code := pre.code
  have l32 : memLoad z (ctxAddr + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 H₁.ctx.availMetaCount :=
    ctx_load hm (by simp [HeapState.ctxFields])
  have l24 : memLoad z (ctxAddr + BitVec.ofNat 64 24) 64 = H₁.ctx.availMeta :=
    ctx_load hm (by simp [HeapState.ctxFields])
  have ne0 : BitVec.ofNat 64 H₁.ctx.availMetaCount ≠ 0 := by
    intro h
    have h2 : (BitVec.ofNat 64 H₁.ctx.availMetaCount).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold areaSlots at hc; omega)] at h2
    omega
  obtain ⟨v₁, st13, e0₁, k₁⟩ := b13_step v z [] (ctx_rw hm (by decide)).1
  rw [l32, ite_eq_right_iff.mpr (fun h => absurd h ne0)] at st13
  obtain ⟨v₂, st14, e0₂, e3₂, k₂⟩ := b14_step v₁ z [] (ctx_rw hm (by decide)).1
  rw [l24] at e3₂
  -- the slot, in a meta area
  have slot : AreaSlot H₁ H₁.ctx.availMeta := availMeta_areaSlot hwf hcnt
  obtain ⟨r, hr, hkind, hwin, -⟩ := hwf.layout.slot_region slot
  have hrw : r.kind.isRW = true := by rw [hkind]; rfl
  have win16 : Within (H₁.ctx.availMeta, 16) r.range := by
    obtain ⟨h1, h2⟩ := hwin; exact ⟨h1, by simp only [metaBytes] at h2; dsimp only at h2 ⊢; omega⟩
  have wslot : Writable image.code z H₁.ctx.availMeta 16 := by
    rw [← code]; exact (region_rw hm hr hrw win16).2
  have w32 : Writable image.code z (ctxAddr + BitVec.ofNat 64 32) 8 := by
    rw [← code]; exact (ctx_rw hm (by decide)).2
  have w24 : Writable image.code z (ctxAddr + BitVec.ofNat 64 24) 8 := by
    rw [← code]; exact (ctx_rw hm (by decide)).2
  obtain ⟨v₃, st15, k₃⟩ := b15_step v₂ z [] w32 w24 (by rw [e3₂]; exact wslot)
  have ez : issue3 z v₂ = memStore (memStore (memStore z (ctxAddr + BitVec.ofNat 64 0x20)
      (BitVec.ofNat 64 H₁.ctx.availMetaCount - 1)) (ctxAddr + BitVec.ofNat 64 0x18)
        (H₁.ctx.availMeta + 40)) H₁.ctx.availMeta (0 : BitVec 128) := by
    simp only [issue3, e0₂, e0₁, l32, e3₂]
  rw [ez] at st15
  obtain ⟨hmem₃, inj₃⟩ := HeapInv.issueAvail_clear hwf hm mid.inj hcnt (0 : BitVec 128)
  -- the stores, as kept bytes
  let z₁ := memStore z (ctxAddr + BitVec.ofNat 64 0x20) (BitVec.ofNat 64 H₁.ctx.availMetaCount - 1)
  let z₂ := memStore z₁ (ctxAddr + BitVec.ofNat 64 0x18) (H₁.ctx.availMeta + 40)
  let z₃ := memStore z₂ H₁.ctx.availMeta (0 : BitVec 128)
  have kb₃ : KeptBytes z z₃ ([(ctxAddr + BitVec.ofNat 64 0x20, 8)] ++ [(ctxAddr + BitVec.ofNat 64 0x18, 8)] ++
      [(H₁.ctx.availMeta, 16)]) :=
    ((KeptBytes.store z _ _).trans (KeptBytes.store z₁ _ _)).trans (KeptBytes.store z₂ _ _)
  have kb : KeptBytes c.call.mem z₃ ([(ctxAddr, ctxSize), (amScratchBase c, amDepth)] ++
      ([(ctxAddr + BitVec.ofNat 64 0x20, 8)] ++ [(ctxAddr + BitVec.ofNat 64 0x18, 8)] ++
        [(H₁.ctx.availMeta, 16)])) := mid.kept.trans kb₃
  -- apartness facts
  have hrc : r ∈ c.H.regions := sReg ▸ hr
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by have := pre.stack.1; unfold amDepth at this; exact this)
  have hs := pre.stack.1
  unfold amDepth at hs
  have sa := pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)
  have ta := pre.scratchApart (c.tp, 8) (by simp)
  have c0 := ctxAddr_toNat
  have rlow := hwf.regionsLow r hr
  obtain ⟨hw1, hw2⟩ := win16
  simp only [Region.range] at hw1 hw2
  have e20 : (ctxAddr + BitVec.ofNat 64 0x20).toNat = ctxAddr.toNat + 0x20 :=
    toNat_add_small (by rw [c0]; omega)
  have e18 : (ctxAddr + BitVec.ofNat 64 0x18).toNat = ctxAddr.toNat + 0x18 :=
    toNat_add_small (by rw [c0]; omega)
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have sar := sa.2.1 r hrc
  have sac := sa.1
  have tar := ta.2.1 r hrc
  have tac := ta.1
  have tls := pre.tlsApart.1
  simp only [NumDisjoint, Region.range, tb, amDepth, ctxSize, c0] at sar sac tar tac tls
  -- the epilogue
  have fr₃ : AmFrame c.call v₃ z₃ := by
    refine (mid.frame.regs ?_ ?_ ?_ ?_ ?_ ?_).kept kb₃ mid.inj (by omega) fun w hw => ?_
    · rw [k₃ 4 (by decide) (by decide) (by decide), k₂ 4 (by decide) (by decide) (by decide),
        k₁ 4 (by decide) (by decide) (by decide)]
    · rw [k₃ 13 (by decide) (by decide) (by decide), k₂ 13 (by decide) (by decide) (by decide),
        k₁ 13 (by decide) (by decide) (by decide)]
    · rw [k₃ 14 (by decide) (by decide) (by decide), k₂ 14 (by decide) (by decide) (by decide),
        k₁ 14 (by decide) (by decide) (by decide)]
    · rw [k₃ 15 (by decide) (by decide) (by decide), k₂ 15 (by decide) (by decide) (by decide),
        k₁ 15 (by decide) (by decide) (by decide)]
    · rw [k₃ 39 (by decide) (by decide) (by decide), k₂ 39 (by decide) (by decide) (by decide),
        k₁ 39 (by decide) (by decide) (by decide)]
    · rw [k₃ 53 (by decide) (by decide) (by decide), k₂ 53 (by decide) (by decide) (by decide),
        k₁ 53 (by decide) (by decide) (by decide)]
    · simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with (rfl | rfl) | rfl
      · refine ⟨by rw [e20]; unfold Memory.userLimit; omega, ?_⟩
        simp only [NumDisjoint, t24, e20]; omega
      · refine ⟨by rw [e18]; unfold Memory.userLimit; omega, ?_⟩
        simp only [NumDisjoint, t24, e18]; omega
      · refine ⟨by dsimp only; omega, ?_⟩
        simp only [NumDisjoint, t24]; omega
  obtain ⟨o, ex5, ret, store, res⟩ := am_return fr₃
  have r3 : word o.values 0 = H₁.ctx.availMeta := by
    rw [res, show word v₃ 3 = word v₂ 3 from congrArg (Value.get 64) (k₃ 3 (by decide) (by decide) (by decide)),
      e3₂]
  have placement : AmPlacement c.H c.call.mem (issueAvail H₁).regions := by
    change AmPlacement c.H c.call.mem H₁.regions
    rw [sReg]; exact AmPlacement.refl c.H c.call.mem
  refine ⟨o, ?_, ⟨ret, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, placement,RegionCoverage.of_members (fun _ hr => sReg ▸ hr)⟩⟩
  · exact ((ExecWithin.step func_am (N := 3) (by decide) (by decide) st13
      (ExecWithin.step func_am (N := 3) (by decide) (by decide) st14
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st15 ex5)))).mono (by omega)
  · rw [store]; exact ⟨HeapWF.issueAvail hwf hcnt, hmem₃, (mid.data.of_kept kb₃).congr rfl rfl rfl rfl⟩
  · rw [store]; exact inj₃
  · rw [store]
    refine pre.errno.of_kept kb pre.inj fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | ((rfl | rfl) | rfl)
    · exact ⟨by rw [c0]; unfold ctxSize Memory.userLimit; omega, by simp only [NumDisjoint, c0, ctxSize]; omega⟩
    · exact ⟨by have := pre.stack.2.1.1; exact this, by simp only [NumDisjoint, tb, amDepth]; omega⟩
    · exact ⟨by rw [e20]; unfold Memory.userLimit; omega, by simp only [NumDisjoint, e20]; omega⟩
    · exact ⟨by rw [e18]; unfold Memory.userLimit; omega, by simp only [NumDisjoint, e18]; omega⟩
    · exact ⟨by dsimp only; omega, by simp only [NumDisjoint]; omega⟩
  · rw [store]
    refine HeapFrameW.of_kept (code := c.E.code) kb pre.inj pre.sys.files (pre.sys.space.imp fun _ h => h.1) (fun w hw => ?_) (fun w hw => ?_)
    · simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | ((rfl | rfl) | rfl)
      · exact pre.inv.2.1.ctxRW.2
      · exact pre.stack.2.2
      · exact (ctx_rw pre.inv.2.1 (by decide)).2
      · exact (ctx_rw pre.inv.2.1 (by decide)).2
      · exact (region_rw pre.inv.2.1 hrc hrw ⟨hw1, hw2⟩).2
    · simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | ((rfl | rfl) | rfl)
      · exact .inl ⟨_, by simp [amWrites], within_refl _⟩
      · exact .inl ⟨_, by simp [amWrites], within_refl _⟩
      · exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx (by decide)⟩
      · exact .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], within_ctx (by decide)⟩
      · exact .inr ⟨r, List.mem_append_left _ hrc, ⟨hw1, hw2⟩⟩
  · rw [store]; exact pre.sys.of_kept kb
  · exact sB
  · show (H₁.regions.map Region.dataPages).sum + H₁.spent ≤
      (c.H.regions.map Region.dataPages).sum + c.H.spent + 2
    rw [sReg, mid.spent]; omega
  · rw [r3]
    refine ⟨sM, sS, sR, mid.init, fun g hg _ => by rw [← sReg]; exact hg,
      fun g hg _ => by show g ∈ H₁.regions; rw [sReg]; exact hg, .inl ?_,
      fun _ => ⟨slot, issueAvail_issued hwf hcnt, availMeta_fresh hwf hcnt⟩,
      issueAvail_holds hwf hcnt sA (Nat.le_of_eq mid.availCount)⟩
    show H₁.frees.map _ = c.H.frees.map _
    rw [sF]
  · intro _
    rw [r3, store]
    exact memLoad_memStore_kernel image.code z₂ _ (by decide) (by decide) _
      ((wslot.memStore _ _).memStore _ _)
  · rw [store]
    apply (mid.bytes pre).trans
    apply AmBytes.kept pre.inv.1 mid.inj kb₃
    · intro u hu
      simp only [List.mem_append,List.mem_singleton] at hu
      rcases hu with (rfl|rfl)|rfl
      · exact w32.1
      · exact w24.1
      · exact wslot.1
    · intro w hw u hu
      simp only [List.mem_append,List.mem_singleton] at hu
      have self := within_refl w
      rcases hu with (rfl|rfl)|rfl
      · exact NumDisjoint.within self (within_ctx (by decide)) (hw.apartCtx pre.inv.1)
      · exact NumDisjoint.within self (within_ctx (by decide)) (hw.apartCtx pre.inv.1)
      · have away := (mid.carryRange hw).apartSlot hwf slot (fun _ issued _ eq => availMeta_unissued hwf hcnt (eq ▸ issued))
        exact NumDisjoint.within self (show Within (H₁.ctx.availMeta,16) (H₁.ctx.availMeta,metaBytes) from
          ⟨Nat.le_refl _,by dsimp [metaBytes]; omega⟩) away


/-! ## The end of a run -/

/-- **The postcondition survives an expiry** at the return. -/
theorem amPost_kept (c : HeapCall) (rs : List (KernelState × Decision))
    (out : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => amSiteSpec.post c {out with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨shape, H', post⟩
  exact ⟨shape, H', ⟨post.returns, post.inv.expired, AllInjective.expired post.inj, post.errno.expired,
    post.frame.expiredKernel time hf ht hd, post.sys.expiredKernel time hf ht hd, post.dataBase,
    post.dataPages, post.rel, post.zero, post.bytes, post.placement, post.coverage⟩, post.df⟩


/-! ## The end of a pure path -/

/-- A write of a pure path: inside the context, or inside a meta area of the entry's heap. -/
def PureWrite (c : HeapCall) (w : ProvableZdr.Llama2c.Range) : Prop :=
  Within w (ctxAddr, ctxSize) ∨ ∃ a ∈ c.H.metaAddrs ++ c.H.freeAddrs, Within w (a,metaBytes)

/-- Facts about a pure write, from the entry's heap and precondition. -/
theorem PureWrite.facts {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {w : ProvableZdr.Llama2c.Range}
    (h : PureWrite c w) :
    Writable c.E.code c.call.mem w.1 w.2 ∧ w.1.toNat + w.2 ≤ Memory.userLimit ∧
      NumDisjoint (c.tp, 8) w ∧ NumDisjoint (c.call.rsp - BitVec.ofNat 64 24, 32) w ∧
      ((∃ u ∈ amWrites c, Within w u) ∨ ∃ r ∈ c.H.regions ++ c.H.regions, Within w r.range) := by
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by have := pre.stack.1; unfold amDepth at this; exact this)
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have sa := pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)
  have ta := pre.scratchApart (c.tp, 8) (by simp)
  have c0 := ctxAddr_toNat
  rcases h with hw | ⟨a, member, sub⟩
  · have h1 := hw.1
    have h2 := hw.2
    have sac := sa.1
    have tac := ta.1
    simp only [NumDisjoint, tb, amDepth, ctxSize, c0] at sac tac h1 h2
    refine ⟨pre.inv.2.1.ctxRW.2.sub hw.1 hw.2, by unfold Memory.userLimit; omega, ?_, ?_,
      .inl ⟨(ctxAddr, ctxSize), by simp [amWrites], hw⟩⟩ <;> simp only [NumDisjoint, t24] <;> omega
  · obtain ⟨r,hr,hk,location,_⟩ := pre.inv.1.layout.slot_region (pre.inv.1.layout.areaSlot_of_issued member)
    have hw : Within w r.range := ⟨Nat.le_trans location.1 sub.1,Nat.le_trans sub.2 location.2⟩
    have h1 := hw.1
    have h2 := hw.2
    have sar := sa.2.1 r hr
    have tar := ta.2.1 r hr
    have rlow := pre.inv.1.regionsLow r hr
    simp only [NumDisjoint, Region.range, tb, amDepth] at sar tar h1 h2
    have hrw : r.kind.isRW = true := by rw [hk]; rfl
    refine ⟨(pre.inv.2.1.rw r hr hrw).2.sub hw.1 hw.2, by omega, ?_, ?_,
      .inr ⟨r, List.mem_append_left _ hr, hw⟩⟩ <;> simp only [NumDisjoint, t24] <;> omega

/-- **The end of a pure path**: from block 5, with the path's stores inside the context and meta
areas, the new heap `H'` well formed and in memory over the entry's regions, and its relation to
the entry's heap, the postcondition. -/
theorem finish_pure {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ H' : HeapState}
    {v v' : Regs} {z z' : KernelData} {W : List ProvableZdr.Llama2c.Range} (mid : AmMid c H₁ v z)
    (kb : KeptBytes z z' W) (hW : ∀ w ∈ W, PureWrite c w)
    (wf' : HeapWF c.E H') (mem' : HeapMem c.E z' H') (regs' : H'.regions = H₁.regions)
    (base' : H'.dataBase = H₁.dataBase) (brk' : H'.ctx.brk = H₁.ctx.brk)
    (spent' : H'.spent = H₁.spent) {r : BitVec 64}
    (rel : AmRel c.H H' r)
    (zero : r ≠ 0 → memLoad z' r 128 = 0)
    (e4 : v'[4] = v[4]) (e13 : v'[13] = v[13]) (e14 : v'[14] = v[14]) (e15 : v'[15] = v[15])
    (e39 : v'[39] = v[39]) (e53 : v'[53] = v[53]) (res : word v' 3 = r) :
    ∃ o, ExecWithin image 6 (blk 5 Fn.__malloc_alloc_meta.b5 v' z' []) o ∧ AmHeapPost c o H' := by
  obtain ⟨-, -, -, -, -, sReg, sB⟩ := mid.same
  have hs := pre.stack.1
  unfold amDepth at hs
  have fr : AmFrame c.call v' z' :=
    (mid.frame.regs e4 e13 e14 e15 e39 e53).kept kb mid.inj (by omega) fun w hw =>
      ⟨((hW w hw).facts pre).2.1, ((hW w hw).facts pre).2.2.2.1⟩
  obtain ⟨o, ex, ret, store, res'⟩ := am_return fr
  have kball := mid.kept.trans kb
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by have := pre.stack.1; unfold amDepth at this; exact this)
  have tls := pre.tlsApart.1
  have ta := pre.scratchApart (c.tp, 8) (by simp)
  have c0 := ctxAddr_toNat
  have tac := ta.1
  simp only [NumDisjoint, tb, amDepth, ctxSize, c0] at tls tac
  have inj' : AllInjective z' := mid.inj.of_space kb.space
  refine ⟨o, ex, ⟨ret, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [regs',sReg]; exact AmPlacement.refl c.H c.call.mem,RegionCoverage.of_members (by rw [regs',sReg]; exact fun _ hr => hr)⟩⟩
  · rw [store]
    exact ⟨wf', mem', (mid.data.of_kept kb).congr regs' base' brk' spent'⟩
  · rw [store]; exact inj'
  · rw [store]
    refine pre.errno.of_kept kball pre.inj fun w hw => ?_
    rcases List.mem_append.1 hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨by rw [c0]; unfold ctxSize Memory.userLimit; omega, by simp only [NumDisjoint, c0, ctxSize]; omega⟩
      · exact ⟨pre.stack.2.1.1, by simp only [NumDisjoint, tb, amDepth]; omega⟩
    · exact ⟨((hW w hw).facts pre).2.1, ((hW w hw).facts pre).2.2.1⟩
  · rw [store]
    refine HeapFrameW.of_kept (code := c.E.code) kball pre.inj pre.sys.files (pre.sys.space.imp fun _ h => h.1) (fun w hw => ?_) (fun w hw => ?_)
    · rcases List.mem_append.1 hw with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact pre.inv.2.1.ctxRW.2
        · exact pre.stack.2.2
      · exact ((hW w hw).facts pre).1
    · rcases List.mem_append.1 hw with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact .inl ⟨_, by simp [amWrites], within_refl _⟩
        · exact .inl ⟨_, by simp [amWrites], within_refl _⟩
      · rcases ((hW w hw).facts pre).2.2.2.2 with h | ⟨r, hr, hw'⟩
        · exact .inl h
        · exact .inr ⟨r, by simp only [List.mem_append] at hr ⊢; exact .inl (hr.elim id id), hw'⟩
  · rw [store]; exact pre.sys.of_kept kball
  · rw [base', sB]
  · show (H'.regions.map Region.dataPages).sum + H'.spent ≤
      (c.H.regions.map Region.dataPages).sum + c.H.spent + 2
    rw [regs', sReg, spent', mid.spent]; omega
  · rw [res', res]; exact rel
  · rw [res', res, store]; exact zero
  · rw [store]
    apply (mid.bytes pre).trans
    apply AmBytes.kept pre.inv.1 mid.inj kb (fun w hw => ((hW w hw).facts pre).2.1)
    intro a ha w hw
    rcases hW w hw with ctx | ⟨b,member,part⟩
    · exact NumDisjoint.within (within_refl _) ctx (ha.apartCtx pre.inv.1)
    · exact listed_apart pre.inv.1 ha member part

end ProvableZdr.Mallocng.AM
