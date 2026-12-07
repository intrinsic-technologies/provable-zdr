import ProvableZdr.Mallocng.AllocMeta.Paths
import ProvableZdr.Llama2c.Musl.Fn.Memcpy
import ProvableZdr.Mallocng.AllocMeta.CtxMem

/-!
# `alloc_meta`'s path (i): `get_random_secret` and `init_done = 1`

With `init_done = 0` (blocks 6–12): the stack slot at `rsp - 32` gets the default secret (its
address times `0x41c64e6d`), the scan walks `libc.auxv`'s pairs (`ScanAt`, one pair per round:
b8, b9, then b7, or b10 `memcpy(&secret, value + 8, 8)` and b11), and at the vector's end b12
stores `init_done = 1` and the slot into `ctx.secret`. The heap is the entry's with the new secret
and `init_done = 1` (`AmMid` at block 1). The secret's value does not matter: before the first
`alloc_meta` there is no area whose `check` must match it.
-/

namespace ProvableZdr.Mallocng.AM

set_option maxRecDepth 8192

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes load_store_apart
  savedControls savedControls_of_eq StepsLe StepsLe.blockAt StepsLe.call StepsLe.trans StepsLe.mono
  StepsLe.refl memcpySpec memcpy_within)

/-- The frame survives a register update keeping RSP, R13–R15 and the saved controls. -/
theorem AmFrame.regs' {c : Call} {v v' : Regs} {z : KernelData} (h : AmFrame c v z)
    (e4 : word v' 4 = word v 4) (e13 : word v' 13 = word v 13) (e14 : word v' 14 = word v 14)
    (e15 : word v' 15 = word v 15) (ctl : savedControls v' = savedControls v) : AmFrame c v' z :=
  ⟨e4.trans h.rsp, e13.trans h.r13, e14.trans h.r14, e15.trans h.r15, ctl.trans h.ctl,
    h.rbx, h.rbp, h.r12, h.ret, h.low⟩

theorem ofNat_add8 (p : BitVec 64) (k : Nat) : p + BitVec.ofNat 64 k + 8 = p + BitVec.ofNat 64 (k + 8) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (8 : BitVec 64).toNat = 8 from rfl]; omega

theorem ofNat_add16 (k : Nat) : BitVec.ofNat 64 (16 * k) + 16 = BitVec.ofNat 64 (16 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (16 : BitVec 64).toNat = 16 from rfl]; omega

/-- The 48 bytes below RSP the scan writes: the pushes, the secret slot, `memcpy`'s return
address. -/
abbrev scanWin (c : HeapCall) : ProvableZdr.Llama2c.Range := (c.call.rsp - BitVec.ofNat 64 48, 48)

/-- **The scan at round `i`** (block 8): the frame; RDX the vector, RBX `16 i`, RBP the secret
slot, DF the entry's; the store the entry's but for the 48 bytes below RSP. -/
structure ScanAt (c : HeapCall) (p : BitVec 64) (i : Nat) (v : Regs) (z : KernelData) : Prop where
  frame : AmFrame c.call v z
  r2 : word v 2 = p
  r3 : word v 3 = BitVec.ofNat 64 (16 * i)
  r5 : word v 5 = c.call.rsp - 32
  r22 : v[22] = c.call.args[22]
  kept : KeptBytes c.call.mem z [scanWin c]

theorem rsp40_8 (x : BitVec 64) : x - 40 + 8 = x - 32 := by bv_omega
theorem rsp40m8 (x : BitVec 64) : x - 40 - 8 = x - BitVec.ofNat 64 48 := by bv_omega

/-- **One round of the scan**: a nonzero key; `AT_RANDOM`'s value + 8 copied into the slot. -/
theorem scan_step {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) (h0 : c.H.ctx.initDone = 0)
    {aux : List (Nat × Nat)} (hAt : Musl.AuxvAt c.call.mem (memLoad c.call.mem libcAuxvAddr 64) aux)
    (hdV : NumDisjoint (memLoad c.call.mem libcAuxvAddr 64, 16 * aux.length + 8)
      (amScratchBase c, amDepth + 8))
    (hdA : NumDisjoint (libcAuxvAddr, 8) (amScratchBase c, amDepth + 8))
    (hR : ∀ e ∈ aux, e.1 = 25 → Readable c.call.mem (BitVec.ofNat 64 e.2 + 8) 8 ∧
      NumDisjoint (BitVec.ofNat 64 e.2 + 8, 8) (amScratchBase c, amDepth + 8))
    (rA : Readable c.call.mem libcAuxvAddr 8)
    {i : Nat} (hi : i < aux.length) {v : Regs} {z : KernelData} (s : List (Frame KernelData))
    (h : ScanAt c (memLoad c.call.mem libcAuxvAddr 64) i v z) :
    ∃ v' z', StepsLe image 80 (blk 8 Fn.__malloc_alloc_meta.b8 v z s)
      (blk 8 Fn.__malloc_alloc_meta.b8 v' z' s) ∧
      ScanAt c (memLoad c.call.mem libcAuxvAddr 64) (i + 1) v' z' := by
  obtain ⟨rV, entries, -⟩ := hAt
  obtain ⟨k0, klt, vlt, lk, lv⟩ := entries i hi
  generalize hp : memLoad c.call.mem libcAuxvAddr 64 = p at *
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by unfold amDepth; omega)
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t32 : (c.call.rsp - BitVec.ofNat 64 32).toNat = c.call.rsp.toNat - 32 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t32' : (c.call.rsp - 32).toNat = c.call.rsp.toNat - 32 := t32
  have e8 : (8 : BitVec 64).toNat = 8 := rfl
  have lowV := rV.1
  have lowR := pre.ret.1.1
  simp only [NumDisjoint, tb, amDepth] at hdV hdA
  have ek : (p + BitVec.ofNat 64 (16 * i)).toNat = p.toNat + 16 * i :=
    toNat_add_ofNat (n := 16 * aux.length + 8) lowV (by omega)
  have ev : (p + BitVec.ofNat 64 (16 * i + 8)).toNat = p.toNat + (16 * i + 8) :=
    toNat_add_ofNat (n := 16 * aux.length + 8) lowV (by omega)
  have inj := pre.inj
  -- the vector reads the same in `z`
  have ldz {a : BitVec 64} (lo : p.toNat ≤ a.toNat) (hi' : a.toNat + 8 ≤ p.toNat + (16 * aux.length + 8)) :
      memLoad z a 64 = memLoad c.call.mem a 64 :=
    h.kept.load_disj inj (by omega) fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨by simp only [t48]; omega, by simp only [NumDisjoint, t48]; omega⟩
  have rk : Readable z (p + BitVec.ofNat 64 (16 * i)) 8 :=
    h.kept.readable (rV.sub (by rw [ek]; omega) (by rw [ek]; omega))
  have key : memLoad z (p + BitVec.ofNat 64 (16 * i)) 64 = BitVec.ofNat 64 aux[i].1 := by
    rw [ldz (by rw [ek]; omega) (by rw [ek]; omega), lk]
  have kne : BitVec.ofNat 64 aux[i].1 ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt klt] at this; exact k0 this
  -- block 8
  obtain ⟨v₁, st8, e0₁, k₁⟩ := b8_step v z s (by rw [h.r2, h.r3]; exact rk)
  rw [h.r2, h.r3, key, if_neg kne] at st8
  rw [h.r2, h.r3, key] at e0₁
  have p8 : StepsLe image 3 (blk 8 Fn.__malloc_alloc_meta.b8 v z s) (blk 9 Fn.__malloc_alloc_meta.b9 v₁ z s) :=
    StepsLe.blockAt func_am st8 (by decide)
  -- block 9
  obtain ⟨v₂, st9, k₂⟩ := b9_step v₁ z s
  have g2 (j : Nat) (hj : j < Reg.count) (h0 : j ≠ 0) (h19 : j ≠ 19) : v₂[j] = v[j] := by
    rw [k₂ j hj h19, k₁ j hj h0 h19]
  by_cases h25 : aux[i].1 = 25
  · -- `AT_RANDOM`: `memcpy(&secret, value + 8, 8)`
    have e0 : word v₁ 0 = 25 := by rw [e0₁, h25]; rfl
    rw [if_pos e0] at st9
    have p9 : StepsLe image 2 (blk 9 Fn.__malloc_alloc_meta.b9 v₁ z s)
        (blk 10 Fn.__malloc_alloc_meta.b10 v₂ z s) := StepsLe.blockAt func_am st9 (by decide)
    obtain ⟨rE, dE⟩ := hR aux[i] (List.getElem_mem _) h25
    simp only [NumDisjoint, tb, amDepth] at dE
    have w2 : word v₂ 2 = p := by rw [show word v₂ 2 = word v 2 from congrArg (Value.get 64) (g2 2 (by decide) (by decide) (by decide)), h.r2]
    have w3 : word v₂ 3 = BitVec.ofNat 64 (16 * i) := by
      rw [show word v₂ 3 = word v 3 from congrArg (Value.get 64) (g2 3 (by decide) (by decide) (by decide)), h.r3]
    have w4 : word v₂ 4 = c.call.rsp - 40 := by
      rw [show word v₂ 4 = word v 4 from congrArg (Value.get 64) (g2 4 (by decide) (by decide) (by decide)), h.frame.rsp]
    have w5 : word v₂ 5 = c.call.rsp - 32 := by
      rw [show word v₂ 5 = word v 5 from congrArg (Value.get 64) (g2 5 (by decide) (by decide) (by decide)), h.r5]
    have rv8 : Readable z (p + BitVec.ofNat 64 (16 * i) + 8) 8 := by
      rw [ofNat_add8]; exact h.kept.readable (rV.sub (by rw [ev]; omega) (by rw [ev]; omega))
    have val : memLoad z (p + BitVec.ofNat 64 (16 * i) + 8) 64 = BitVec.ofNat 64 aux[i].2 := by
      rw [ofNat_add8, ldz (by rw [ev]; omega) (by rw [ev]; omega), lv]
    obtain ⟨⟨rW48, wW48⟩, ⟨rW32, wW32⟩⟩ :
        (Readable c.call.mem (c.call.rsp - BitVec.ofNat 64 48) 8 ∧
          Writable c.E.code c.call.mem (c.call.rsp - BitVec.ofNat 64 48) 8) ∧
        (Readable c.call.mem (c.call.rsp - BitVec.ofNat 64 32) 8 ∧
          Writable c.E.code c.call.mem (c.call.rsp - BitVec.ofNat 64 32) 8) :=
      ⟨win pre.stack (by decide) (by decide), win pre.stack (by decide) (by decide)⟩
    rw [pre.code] at wW48 wW32
    obtain ⟨u, st10, u2, u4, u6, u7, ku⟩ := b10_call v₂ z s (by rw [w2, w3]; exact rv8)
      (by rw [w4, rsp40m8]; exact h.kept.writable wW48)
    rw [w4, rsp40m8] at st10
    rw [w2, w3, val] at u6
    rw [w4, rsp40m8] at u4
    rw [w5] at u7
    let zc := memStore z (c.call.rsp - BitVec.ofNat 64 48) (0x406a89 : BitVec 64)
    have injz : AllInjective z := inj.of_space h.kept.space
    have injc : AllInjective zc := injz.of_space (space_memStore _ _ _)
    have kc : KeptBytes z zc [(c.call.rsp - BitVec.ofNat 64 48, 8)] := KeptBytes.store _ _ _
    have pushed : memLoad zc (c.call.rsp - BitVec.ofNat 64 48) 64 = 0x406a89 :=
      memLoad_memStore_kernel image.code z _ (by decide) (by decide) _ (h.kept.writable wW48)
    have hpre : (memcpySpec image.code).pre (⟨u, zc⟩ : Call) u zc := by
      refine ⟨⟨rfl, rfl⟩, injc, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
      · show u[22].get 1 = 0
        rw [ku 22 (by decide) (by decide) (by decide) (by decide) (by decide),
          g2 22 (by decide) (by decide) (by decide), h.r22]; exact pre.df
      · rw [u6, u2]; exact (kc.readable (h.kept.readable rE))
      · rw [u7, u2]; exact kc.writable (h.kept.writable wW32)
      · rw [u6, u7, u2]
        have eE : (BitVec.ofNat 64 aux[i].2 + 8).toNat + 8 ≤ Memory.userLimit := rE.1
        simp only [NumDisjoint, t32', e8]; omega
      · show Readable zc (word u 4) 8; rw [u4]; exact kc.readable (h.kept.readable rW48)
      · show (memLoad zc (word u 4) 64).toNat < _; rw [u4, pushed]; decide
      · show NumDisjoint (word u 4, 8) (word u 7, (word u 2).toNat)
        rw [u4, u7, u2]; simp only [NumDisjoint, t48, t32', e8]; omega
    obtain ⟨o, ⟨⟨tag, o4, saved⟩, o0, o22, kb, -⟩, cont⟩ := StepsLe.call memcpy_within func_am st10 hpre
    have accept : Frame.accepts (some ⟨64, 0x406a89⟩) o.tag = true := by
      rw [tag]; show Frame.accepts _ (some ⟨64, memLoad zc (word u 4) 64⟩) = true
      rw [u4, pushed]; simp [Frame.accepts]
    have p10 := cont _ accept (Thread.enter_of_blocks func_am (body := Fn.__malloc_alloc_meta.b11 place___malloc_alloc_meta)
      rfl o.values o.store s)
    -- the store after `memcpy`
    rw [u7, u2] at kb
    have kz : KeptBytes z o.store ([(c.call.rsp - BitVec.ofNat 64 48, 8)] ++ [(c.call.rsp - 32, 8)]) :=
      kc.trans kb
    have kall : KeptBytes c.call.mem o.store [scanWin c] := h.kept.absorb kz fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, List.mem_singleton_self _, by simp only [t48]; omega, by simp only [t48]; omega,
          by simp only [t48]; omega⟩
      · exact ⟨_, List.mem_singleton_self _, by change _ ≤ (c.call.rsp - BitVec.ofNat 64 32).toNat; simp only [t48, t32]; omega,
          by change (c.call.rsp - BitVec.ofNat 64 32).toNat + 8 ≤ _; simp only [t48, t32]; omega,
          by simp only [t48]; omega⟩
    -- block 11: `libc.auxv` again
    have lA : memLoad o.store libcAuxvAddr 64 = p := by
      rw [kall.load_disj inj rA.1 (fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        exact ⟨by simp only [t48]; omega, by simp only [NumDisjoint, t48]; omega⟩), hp]
    obtain ⟨v₄, st11, e2₄, k₄⟩ := b11_step o.values o.store s (kall.readable rA)
    rw [lA] at e2₄
    have p11 : StepsLe image 2 (blk 11 Fn.__malloc_alloc_meta.b11 o.values o.store s)
        (blk 7 Fn.__malloc_alloc_meta.b7 v₄ o.store s) := StepsLe.blockAt func_am st11 (by decide)
    obtain ⟨v₅, st7, e3₅, k₅⟩ := b7_step v₄ o.store s
    have p7 : StepsLe image 1 (blk 7 Fn.__malloc_alloc_meta.b7 v₄ o.store s)
        (blk 8 Fn.__malloc_alloc_meta.b8 v₅ o.store s) := StepsLe.blockAt func_am st7 (by decide)
    have g5 (j : Nat) (hj : j < Reg.count) (h2 : j ≠ 2) (h3 : j ≠ 3) : v₅[j] = o.values[j] := by
      rw [k₅ j hj h3, k₄ j hj h2]
    obtain ⟨s3, s5, s12, s13, s14, s15, sc⟩ := saved
    refine ⟨v₅, o.store, (((p8.trans p9).trans p10).trans (p11.trans p7)).mono ?_, ⟨?_, ?_, ?_, ?_, ?_, kall⟩⟩
    · change 3 + 2 + (max 1 ((Fn.__malloc_alloc_meta.counts 10).length - 0) + (ProvableZdr.Llama2c.Memcpy.bound (word u 2).toNat + 1)) + (2 + 1) ≤ 80
      rw [u2]; simp only [ProvableZdr.Llama2c.Memcpy.bound]
      have : (Fn.__malloc_alloc_meta.counts 10).length ≤ 6 := by decide
      have e8 : (8 : BitVec 64).toNat = 8 := rfl
      rw [e8]; omega
    · refine (AmFrame.regs' h.frame ?_ ?_ ?_ ?_ ?_).kept kz injz (by omega) fun w hw => ?_
      · rw [show word v₅ 4 = word o.values 4 from congrArg (Value.get 64) (g5 4 (by decide) (by decide) (by decide)),
          o4]; show word u 4 + 8 = word v 4; rw [u4, h.frame.rsp]; bv_omega
      · rw [show word v₅ 13 = word o.values 13 from congrArg (Value.get 64) (g5 13 (by decide) (by decide) (by decide)),
          s13, show word u 13 = word v₂ 13 from congrArg (Value.get 64) (ku 13 (by decide) (by decide) (by decide) (by decide) (by decide)),
          show word v₂ 13 = word v 13 from congrArg (Value.get 64) (g2 13 (by decide) (by decide) (by decide))]
      · rw [show word v₅ 14 = word o.values 14 from congrArg (Value.get 64) (g5 14 (by decide) (by decide) (by decide)),
          s14, show word u 14 = word v₂ 14 from congrArg (Value.get 64) (ku 14 (by decide) (by decide) (by decide) (by decide) (by decide)),
          show word v₂ 14 = word v 14 from congrArg (Value.get 64) (g2 14 (by decide) (by decide) (by decide))]
      · rw [show word v₅ 15 = word o.values 15 from congrArg (Value.get 64) (g5 15 (by decide) (by decide) (by decide)),
          s15, show word u 15 = word v₂ 15 from congrArg (Value.get 64) (ku 15 (by decide) (by decide) (by decide) (by decide) (by decide)),
          show word v₂ 15 = word v 15 from congrArg (Value.get 64) (g2 15 (by decide) (by decide) (by decide))]
      · refine Eq.trans (savedControls_of_eq ?_ ?_) (sc.trans (savedControls_of_eq ?_ ?_))
        · rw [g5 53 (by decide) (by decide) (by decide)]
        · rw [g5 39 (by decide) (by decide) (by decide)]
        · rw [ku 53 (by decide) (by decide) (by decide) (by decide) (by decide), g2 53 (by decide) (by decide) (by decide)]
        · rw [ku 39 (by decide) (by decide) (by decide) (by decide) (by decide), g2 39 (by decide) (by decide) (by decide)]
      · simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨by simp only [t48]; omega, by simp only [NumDisjoint, t48]; change _ ∨ _; simp only [ProvableZdr.Llama2c.rsp_sub_toNat (show 24 ≤ c.call.rsp.toNat by omega)]; omega⟩
        · exact ⟨by change (c.call.rsp - BitVec.ofNat 64 32).toNat + 8 ≤ _; omega, by
            simp only [NumDisjoint]; change _ ∨ _
            simp only [ProvableZdr.Llama2c.rsp_sub_toNat (show 24 ≤ c.call.rsp.toNat by omega)]
            change _ ∨ (c.call.rsp - BitVec.ofNat 64 32).toNat + 8 ≤ _; omega⟩
    · rw [show word v₅ 2 = word v₄ 2 from congrArg (Value.get 64) (k₅ 2 (by decide) (by decide)), e2₄]
    · rw [e3₅, show word v₄ 3 = word o.values 3 from congrArg (Value.get 64) (k₄ 3 (by decide) (by decide)),
        s3, show word u 3 = word v₂ 3 from congrArg (Value.get 64) (ku 3 (by decide) (by decide) (by decide) (by decide) (by decide)),
        w3, ofNat_add16]
    · rw [show word v₅ 5 = word o.values 5 from congrArg (Value.get 64) (g5 5 (by decide) (by decide) (by decide)),
        s5, show word u 5 = word v₂ 5 from congrArg (Value.get 64) (ku 5 (by decide) (by decide) (by decide) (by decide) (by decide)), w5]
    · rw [g5 22 (by decide) (by decide) (by decide), o22, ku 22 (by decide) (by decide) (by decide) (by decide) (by decide),
        g2 22 (by decide) (by decide) (by decide), h.r22]
  · -- another key: the next pair
    have e0 : word v₁ 0 ≠ 25 := by
      rw [e0₁]; intro e; apply h25
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt klt] at this; exact this
    rw [if_neg e0] at st9
    have p9 : StepsLe image 2 (blk 9 Fn.__malloc_alloc_meta.b9 v₁ z s)
        (blk 7 Fn.__malloc_alloc_meta.b7 v₂ z s) := StepsLe.blockAt func_am st9 (by decide)
    obtain ⟨v₃, st7, e3₃, k₃⟩ := b7_step v₂ z s
    have p7 : StepsLe image 1 (blk 7 Fn.__malloc_alloc_meta.b7 v₂ z s)
        (blk 8 Fn.__malloc_alloc_meta.b8 v₃ z s) := StepsLe.blockAt func_am st7 (by decide)
    have g3 (j : Nat) (hj : j < Reg.count) (h0 : j ≠ 0) (h3 : j ≠ 3) (h19 : j ≠ 19) : v₃[j] = v[j] := by
      rw [k₃ j hj h3, g2 j hj h0 h19]
    refine ⟨v₃, z, ((p8.trans p9).trans p7).mono (by omega), ⟨?_, ?_, ?_, ?_, ?_, h.kept⟩⟩
    · exact h.frame.regs (g3 4 (by decide) (by decide) (by decide) (by decide))
        (g3 13 (by decide) (by decide) (by decide) (by decide)) (g3 14 (by decide) (by decide) (by decide) (by decide))
        (g3 15 (by decide) (by decide) (by decide) (by decide)) (g3 39 (by decide) (by decide) (by decide) (by decide))
        (g3 53 (by decide) (by decide) (by decide) (by decide))
    · rw [show word v₃ 2 = word v 2 from congrArg (Value.get 64) (g3 2 (by decide) (by decide) (by decide) (by decide)), h.r2]
    · rw [e3₃, show word v₂ 3 = word v 3 from congrArg (Value.get 64) (g2 3 (by decide) (by decide) (by decide)),
        h.r3, ofNat_add16]
    · rw [show word v₃ 5 = word v 5 from congrArg (Value.get 64) (g3 5 (by decide) (by decide) (by decide) (by decide)), h.r5]
    · rw [g3 22 (by decide) (by decide) (by decide) (by decide), h.r22]


/-- **The scan to the vector's end.** -/
theorem scan_loop {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) (h0 : c.H.ctx.initDone = 0)
    {aux : List (Nat × Nat)} (hAt : Musl.AuxvAt c.call.mem (memLoad c.call.mem libcAuxvAddr 64) aux)
    (hdV : NumDisjoint (memLoad c.call.mem libcAuxvAddr 64, 16 * aux.length + 8)
      (amScratchBase c, amDepth + 8))
    (hdA : NumDisjoint (libcAuxvAddr, 8) (amScratchBase c, amDepth + 8))
    (hR : ∀ e ∈ aux, e.1 = 25 → Readable c.call.mem (BitVec.ofNat 64 e.2 + 8) 8 ∧
      NumDisjoint (BitVec.ofNat 64 e.2 + 8, 8) (amScratchBase c, amDepth + 8))
    (rA : Readable c.call.mem libcAuxvAddr 8) (s : List (Frame KernelData)) :
    ∀ n i (v : Regs) (z : KernelData), aux.length - i = n → i ≤ aux.length →
      ScanAt c (memLoad c.call.mem libcAuxvAddr 64) i v z →
      ∃ v' z', StepsLe image (80 * n) (blk 8 Fn.__malloc_alloc_meta.b8 v z s)
        (blk 8 Fn.__malloc_alloc_meta.b8 v' z' s) ∧
        ScanAt c (memLoad c.call.mem libcAuxvAddr 64) aux.length v' z'
  | 0, i, v, z, hn, hle, h => ⟨v, z, StepsLe.refl image _, by
      have e : i = aux.length := by omega
      subst e; exact h⟩
  | n + 1, i, v, z, hn, hle, h => by
      obtain ⟨v₁, z₁, p₁, h₁⟩ := scan_step pre h0 hAt hdV hdA hR rA (by omega) s h
      obtain ⟨v', z', p', h'⟩ := scan_loop pre h0 hAt hdV hdA hR rA s n (i + 1) v₁ z₁ (by omega) (by omega) h₁
      exact ⟨v', z', (p₁.trans p').mono (by omega), h'⟩

/-- **The scan's start** (b6): the default secret in the slot, RDX the vector, RBX 0. -/
theorem scan_start {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) (s : List (Frame KernelData))
    {v : Regs} (fr : AmFrame c.call v (push3 c.call.mem c.call.args))
    (kb : KeptBytes c.call.mem (push3 c.call.mem c.call.args) [(c.call.rsp - BitVec.ofNat 64 24, 24)])
    (keep : ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 4 → i ≠ 19 → v[i] = c.call.args[i])
    (rA : Readable c.call.mem libcAuxvAddr 8)
    (hdA : NumDisjoint (libcAuxvAddr, 8) (amScratchBase c, amDepth + 8)) :
    ∃ v₁ z₁, StepsLe image 6 (blk 6 Fn.__malloc_alloc_meta.b6 v (push3 c.call.mem c.call.args) s)
      (blk 8 Fn.__malloc_alloc_meta.b8 v₁ z₁ s) ∧
      ScanAt c (memLoad c.call.mem libcAuxvAddr 64) 0 v₁ z₁ := by
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by unfold amDepth; omega)
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t32 : (c.call.rsp - BitVec.ofNat 64 32).toNat = c.call.rsp.toNat - 32 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  simp only [NumDisjoint, tb, amDepth] at hdA
  have lowR := pre.ret.1.1
  obtain ⟨-, wW32⟩ := win pre.stack (k := 32) (n := 8) (by decide) (by decide)
  rw [pre.code] at wW32
  have a8 : word v 4 + 8 = c.call.rsp - BitVec.ofNat 64 32 := by rw [fr.rsp, rsp40_8]; rfl
  have lA : memLoad (push3 c.call.mem c.call.args) libcAuxvAddr 64 = memLoad c.call.mem libcAuxvAddr 64 :=
    kb.load_disj pre.inj rA.1 fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨by simp only [t24]; omega, by simp only [NumDisjoint, t24]; omega⟩
  obtain ⟨v₁, st6, e2, e3, e5, k₁⟩ := b6_step v (push3 c.call.mem c.call.args) s (kb.readable rA)
    (by rw [a8]; exact kb.writable wW32)
  rw [a8] at st6
  have kb₁ := kb.trans (KeptBytes.store (push3 c.call.mem c.call.args) (c.call.rsp - BitVec.ofNat 64 32)
    ((c.call.rsp - BitVec.ofNat 64 32) * 1103515245))
  refine ⟨v₁, _, StepsLe.blockAt func_am st6 (by decide), ⟨?_, by rw [e2, lA], by rw [e3]; rfl,
    by rw [e5, fr.rsp, rsp40_8], ?_, ?_⟩⟩
  · refine (fr.regs (k₁ 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (k₁ 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (k₁ 14 (by decide) (by decide) (by decide) (by decide) (by decide))
      (k₁ 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (k₁ 39 (by decide) (by decide) (by decide) (by decide) (by decide))
      (k₁ 53 (by decide) (by decide) (by decide) (by decide) (by decide))).kept
      (KeptBytes.store _ _ _) (pre.inj.of_space kb.space) (by omega) fun w hw => ?_
    rw [List.mem_singleton] at hw; subst hw
    exact ⟨by simp only [t32]; omega, by simp only [NumDisjoint, t32, t24]; omega⟩
  · rw [k₁ 22 (by decide) (by decide) (by decide) (by decide) (by decide),
      keep 22 (by decide) (by decide) (by decide) (by decide)]
  · refine (KeptBytes.refl c.call.mem [scanWin c]).absorb kb₁ fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, List.mem_singleton_self _, by simp only [t48, t24]; omega, by simp only [t48, t24]; omega,
        by simp only [t48]; omega⟩
    · exact ⟨_, List.mem_singleton_self _, by simp only [t48, t32]; omega, by simp only [t48, t32]; omega,
        by simp only [t48]; omega⟩


/-- **The scan's end** (b8 at the terminator, b12): `init_done = 1`, the slot into `ctx.secret`;
the state at block 1. -/
theorem scan_end {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) (h0 : c.H.ctx.initDone = 0)
    {aux : List (Nat × Nat)} (hAt : Musl.AuxvAt c.call.mem (memLoad c.call.mem libcAuxvAddr 64) aux)
    (hdV : NumDisjoint (memLoad c.call.mem libcAuxvAddr 64, 16 * aux.length + 8)
      (amScratchBase c, amDepth + 8))
    (s : List (Frame KernelData)) {v : Regs} {z : KernelData}
    (h : ScanAt c (memLoad c.call.mem libcAuxvAddr 64) aux.length v z) :
    ∃ v' z' sec, StepsLe image 8 (blk 8 Fn.__malloc_alloc_meta.b8 v z s)
      (blk 1 Fn.__malloc_alloc_meta.b1 v' z' s) ∧
      AmMid c { c.H with ctx := { c.H.ctx with secret := sec, initDone := 1 } } v' z' := by
  obtain ⟨rV, -, term⟩ := hAt
  generalize hp : memLoad c.call.mem libcAuxvAddr 64 = p at *
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by unfold amDepth; omega)
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t24 : (c.call.rsp - BitVec.ofNat 64 24).toNat = c.call.rsp.toNat - 24 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have lowV := rV.1
  have lowR := pre.ret.1.1
  simp only [NumDisjoint, tb, amDepth] at hdV
  have inj := pre.inj
  have injz : AllInjective z := inj.of_space h.kept.space
  have eT : (p + BitVec.ofNat 64 (16 * aux.length)).toNat = p.toNat + 16 * aux.length :=
    toNat_add_ofNat (n := 16 * aux.length + 8) lowV (by omega)
  have key : memLoad z (p + BitVec.ofNat 64 (16 * aux.length)) 64 = 0 := by
    rw [h.kept.load_disj inj (by rw [eT]; omega) fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      exact ⟨by simp only [t48]; omega, by simp only [NumDisjoint, t48, eT]; omega⟩, term]
  -- block 8, at the terminator
  obtain ⟨v₁, st8, -, k₁⟩ := b8_step v z s (by
    rw [h.r2, h.r3]; exact h.kept.readable (rV.sub (by rw [eT]; omega) (by rw [eT]; omega)))
  rw [h.r2, h.r3, key, if_pos rfl] at st8
  -- block 12
  have hm := pre.inv.2.1
  have hwf := pre.inv.1
  obtain ⟨hA, hM, hF, hS, -⟩ := hwf.empty h0
  have c0 := ctxAddr_toNat
  have sa := pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)
  have sac := sa.1
  simp only [NumDisjoint, tb, amDepth, ctxSize, c0] at sac
  have w4 : word v₁ 4 = c.call.rsp - 40 := by
    rw [show word v₁ 4 = word v 4 from congrArg (Value.get 64) (k₁ 4 (by decide) (by decide) (by decide)),
      h.frame.rsp]
  obtain ⟨rW32, -⟩ := win pre.stack (k := 32) (n := 8) (by decide) (by decide)
  have w8 : Writable image.code z (ctxAddr + BitVec.ofNat 64 8) 4 := by
    rw [← pre.code]; exact h.kept.writable (ctx_rw hm (by decide)).2
  have w0 : Writable image.code z (ctxAddr + BitVec.ofNat 64 0) 8 := by
    rw [← pre.code]; exact h.kept.writable (ctx_rw hm (by decide)).2
  obtain ⟨v₂, st12, k₂⟩ := b12_step v₁ z s w8 (by rw [w4, rsp40_8]; exact h.kept.readable rW32) w0
  generalize hsec : memLoad (memStore z (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32)) (word v₁ 4 + 8) 64 = sec at st12
  -- the heap in `z`, then with the new context
  have hmz : HeapMem c.E z c.H := hm.frame inj h.kept fun w hw => by
    rw [List.mem_singleton] at hw; subst hw
    refine ⟨by simp only [t48]; omega, fun f hf => ?_⟩
    rcases fields_of_empty hA hM hF hS hf with hs' | hc
    · have := (pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)).2.2 f hs'
      simp only [NumDisjoint, tb, amDepth] at this ⊢; rw [t48]; omega
    · have hw := ctxField_within hc
      obtain ⟨h1, h2⟩ := hw
      simp only [Field.range, c0, ctxSize] at h1 h2
      simp only [NumDisjoint, t48, Field.range]; omega
  have hmz' := HeapMem.ofInit hwf.layout hmz injz hA sec
  let z₂ := memStore (memStore z (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32)) (ctxAddr + BitVec.ofNat 64 0) sec
  have e8 : (ctxAddr + BitVec.ofNat 64 8).toNat = ctxAddr.toNat + 8 := toNat_add_small (by rw [c0]; omega)
  have e0 : (ctxAddr + BitVec.ofNat 64 0).toNat = ctxAddr.toNat + 0 := toNat_add_small (by rw [c0]; omega)
  have kb2 : KeptBytes z z₂ ([(ctxAddr + BitVec.ofNat 64 8, 4)] ++ [(ctxAddr + BitVec.ofNat 64 0, 8)]) :=
    (KeptBytes.store z _ _).trans (KeptBytes.store _ _ _)
  refine ⟨v₂, z₂, sec, ((StepsLe.blockAt (n := 3) func_am st8 (by decide)).trans
    (StepsLe.blockAt (n := 5) func_am st12 (by decide))).mono (by omega), ⟨?_, ?_, hmz', ?_, ?_, ?_, rfl, .inr ⟨h0, sec, rfl⟩⟩⟩
  · refine (h.frame.regs ?_ ?_ ?_ ?_ ?_ ?_).kept kb2 injz (by omega) fun w hw => ?_
    · rw [k₂ 4 (by decide) (by decide), k₁ 4 (by decide) (by decide) (by decide)]
    · rw [k₂ 13 (by decide) (by decide), k₁ 13 (by decide) (by decide) (by decide)]
    · rw [k₂ 14 (by decide) (by decide), k₁ 14 (by decide) (by decide) (by decide)]
    · rw [k₂ 15 (by decide) (by decide), k₁ 15 (by decide) (by decide) (by decide)]
    · rw [k₂ 39 (by decide) (by decide), k₁ 39 (by decide) (by decide) (by decide)]
    · rw [k₂ 53 (by decide) (by decide), k₁ 53 (by decide) (by decide) (by decide)]
    · simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨by rw [e8, c0]; unfold Memory.userLimit; omega, by simp only [NumDisjoint, e8, t24, c0]; omega⟩
      · exact ⟨by rw [e0, c0]; unfold Memory.userLimit; omega, by simp only [NumDisjoint, e0, t24, c0]; omega⟩
  · exact HeapWF.withCtx hwf _ (.inr rfl) (fun h => absurd h (show (1 : BitVec 32) ≠ 0 by decide))
      (fun a ha => by simp [HeapState.metaAddrs, HeapState.freeAddrs, hM, hF] at ha)
      hwf.availCount hwf.availMeta hwf.reserve hwf.reserveAligned hwf.brkOk
  · exact ((pre.inv.2.2.of_kept h.kept).of_kept kb2).congr rfl rfl rfl rfl
  · exact injz.of_space kb2.space
  · have kz : KeptBytes c.call.mem z [(ctxAddr, ctxSize), (amScratchBase c, amDepth)] :=
      (KeptBytes.refl c.call.mem _).absorb h.kept fun w hw => by
        rw [List.mem_singleton] at hw; subst hw
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp only [t48, tb]; omega,
          by simp only [t48, tb, amDepth]; omega, by simp only [tb, amDepth]; omega⟩
    have lc : ctxAddr.toNat + ctxSize ≤ Memory.userLimit := by rw [c0]; unfold ctxSize Memory.userLimit; omega
    exact (kz.extend (KeptBytes.store z _ (1 : BitVec 32)) (List.mem_cons_self) (by rw [e8]; omega)
      (by rw [e8]; unfold ctxSize; omega) lc).extend (KeptBytes.store _ _ sec) (List.mem_cons_self)
      (by rw [e0]; omega) (by rw [e0]; unfold ctxSize; omega) lc


/-- **Path (i)**: from block 6 (after the prologue, `init_done = 0`) to block 1 with the entry's
heap, the new secret and `init_done = 1`. -/
theorem init_path {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) (h0 : c.H.ctx.initDone = 0)
    (s : List (Frame KernelData)) {v : Regs} (fr : AmFrame c.call v (push3 c.call.mem c.call.args))
    (kb : KeptBytes c.call.mem (push3 c.call.mem c.call.args) [(c.call.rsp - BitVec.ofNat 64 24, 24)])
    (keep : ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 4 → i ≠ 19 → v[i] = c.call.args[i]) :
    ∃ v' z' sec, StepsLe image (14 + 80 * 64) (blk 6 Fn.__malloc_alloc_meta.b6 v (push3 c.call.mem c.call.args) s)
      (blk 1 Fn.__malloc_alloc_meta.b1 v' z' s) ∧
      AmMid c { c.H with ctx := { c.H.ctx with secret := sec, initDone := 1 } } v' z' := by
  obtain ⟨rA, hdA, aux, hlen, hAt, hdV, hR⟩ := pre.auxv h0
  obtain ⟨v₁, z₁, p₁, h₁⟩ := scan_start pre s fr kb keep rA hdA
  obtain ⟨v₂, z₂, p₂, h₂⟩ := scan_loop pre h0 hAt hdV hdA hR rA s aux.length 0 v₁ z₁ (by omega) (by omega) h₁
  obtain ⟨v₃, z₃, sec, p₃, mid⟩ := scan_end pre h0 hAt hdV s h₂
  exact ⟨v₃, z₃, sec, ((p₁.trans p₂).trans p₃).mono (by omega), mid⟩

end ProvableZdr.Mallocng.AM
