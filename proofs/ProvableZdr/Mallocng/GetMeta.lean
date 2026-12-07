import ProvableZdr.Mallocng.Common
import ProvableZdr.Mallocng.Inv
import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Llama2c.Img.Evals152
import ProvableZdr.Llama2c.Img.Evals153
import ProvableZdr.Llama2c.Img.Evals154
import ProvableZdr.Llama2c.Img.Evals155

/-!
# `get_meta` (mallocng, `0x4063a2`, 78 instructions, 28 blocks, 11 `hlt`)

`get_meta(p)` (`src/malloc/mallocng/meta.h`, out of line in `runq`) checks the in-band header
of the slot pointer `p` and returns its group's meta. Every failed check is `a_crash()`, a `hlt`
(the generator's `.trap` blocks b1, b4, b6, b8, b10, b12, b14, b16, b19, b23, b26). The run of a
valid slot pointer is

  b0 → b2 → b7 → b9 → b11 → b13 → b15 → b17 → (b18 → b20 | b22) → b24 → (b25 →) b27 (`ret`)

**Contract (`getMetaSpec`)**: from `SlotView` (what `HeapInv` gives for an occupied slot), the
function returns the meta in RAX within `getMetaBound` steps, keeps memory, RSP + 8, the
callee-saved registers, FS base, MXCSR controls, and R9-R11 (its callers keep values there
across the call). An `ExecWithin` run ends in `.done`, so none of the 11 `hlt` blocks is
entered: that is the `a_crash` obligation, discharged clause by clause:

| `hlt` | block | check | `SlotView` clause |
|---|---|---|---|
| 0x4063a8 | b1 | `p & 15` | `aligned` |
| 0x4063c5 | b4 | 32-bit offset form, `offset != 0` | `hdr4` (`p[-4] = 0`: branch not taken) |
| 0x4063d1 | b6 | 32-bit offset `<= 0xffff` | `hdr4` (branch not taken) |
| 0x4063ea | b8 | `meta->mem != base` | `base`, `backPtr`, `memPtr` |
| 0x4063f6 | b10 | `index > last_idx` | `idxLe` |
| 0x406400 | b12 | slot in `avail_mask` | `availClear` |
| 0x40640a | b14 | slot in `freed_mask` | `freedClear` |
| 0x406421 | b16 | `area->check != ctx.secret` | `area`, `ctxSecret` |
| 0x40644e | b19 | `offset < size_classes[sc]*index` | `classRange` |
| 0x406473 | b23 | `offset >= size_classes[sc]*(index+1)`, or `sc ∉ [0,48) ∪ {63}` | `classRange`, `scOk` |
| 0x406499 | b26 | `offset > maplen*4096/UNIT - 1` | `inMap` |
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

/-- The activation of `get_meta(p)`: the call, and the occupied slot `p` (RDI) points to. -/
structure GetMetaCtx where
  call : Call
  secret : BitVec 64
  g : Meta
  idx : Nat
  offset : Nat
  hdr : BitVec 8

/-- **`get_meta(p)`**: from the slot view of `p`, return its meta. -/
def getMetaSpec : FnSpec KernelData where
  Ctx := GetMetaCtx
  pre c args m := c.call.Holds args m ∧ c.call.Returnable ∧
    SlotView m c.secret c.g (word args 7) c.idx c.offset c.hdr
  post c o := c.call.Returns o ∧ o.store = c.call.mem ∧ word o.values 0 = c.g.addr ∧
    o.values[9] = c.call.args[9] ∧ o.values[10] = c.call.args[10] ∧
    o.values[11] = c.call.args[11]

namespace GetMeta

private noncomputable abbrev atBlock (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"get_meta", b, 0, ⟨v, body place_get_meta, m⟩, []⟩

/-- What every block keeps: RSP, the callee-saved registers, FS base, MXCSR controls, R9-R11. -/
private def GKeep (v v' : Regs) : Prop :=
  Keep v v' ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[11] = v[11]

private theorem GKeep.refl (v : Regs) : GKeep v v := ⟨Keep.refl v, rfl, rfl, rfl⟩

private theorem GKeep.trans {v₁ v₂ v₃ : Regs} (h₁ : GKeep v₁ v₂) (h₂ : GKeep v₂ v₃) :
    GKeep v₁ v₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem readable_le {m : KernelData} {a : BitVec 64} {n k : Nat} (h : Readable m a n)
    (hk : k ≤ n) : Readable m a k :=
  ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩

/-! ## Block step lemmas -/

theorem low4_zero {p : BitVec 64} (h : p.toNat % 16 = 0) : p.setWidth 8 &&& 15 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (p.setWidth 8).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  omega

macro "gkeep" : tactic => `(tactic| exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)

theorem idx_bits {hdr : BitVec 8} {idx : Nat} (h : hdr.toNat % 32 = idx) :
    BitVec.setWidth 64 (BitVec.setWidth 32 hdr &&& 31) = BitVec.ofNat 64 idx := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  change ((BitVec.setWidth 32 hdr).toNat &&& (2 ^ 5 - 1)) % 2 ^ 64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := hdr.isLt
  omega

theorem off_bits {offset : Nat} (h : offset < 65536) :
    BitVec.setWidth 64 (BitVec.ofNat 16 offset) = BitVec.ofNat 64 offset := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem b0_step (v : Regs) (m : KernelData) (h : (word v 7).toNat % 16 = 0) :
    ∃ v', (atBlock 0 Fn.get_meta.b0 v m).blockStep image = .next (atBlock 2 Fn.get_meta.b2 v' m) ∧
      GKeep v v' ∧ v'[7] = v[7] := by
  have hz : (testFlags (BitVec.setWidth 8 (Value.get 64 v[7]) &&& 15)).ZF.getD false = true := by
    change ((BitVec.setWidth 8 (Value.get 64 v[7]) &&& 15) == 0) = true
    rw [low4_zero (p := Value.get 64 v[7]) h]; rfl
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b0_eval]
  simp only [hz, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

private theorem b2_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h7 : Value.get 64 v[7] = p)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 2 Fn.get_meta.b2 v m).blockStep image = .next (atBlock 7 Fn.get_meta.b7 v' m) ∧
      GKeep v v' ∧ v'[7] = v[7] ∧ Value.get 64 v'[2] = BitVec.ofNat 64 idx ∧
      Value.get 64 v'[6] = BitVec.ofNat 64 offset ∧ Value.get 64 v'[8] = BitVec.ofNat 64 idx := by
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b2_eval]
  simp only [h7, hv.hdr3.1, hv.hdr2.1, hv.hdr4.1, hv.hdr4.2, hv.hdr3.2, hv.hdr2.2, ↓reduceIte]
  have hz : (cmpSpec (0 : BitVec 8) 0).ZF = true := by decide
  simp only [hz, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_⟩
  · exact (BitVec.setWidth_eq _).trans (idx_bits hv.idxEq)
  · exact (BitVec.setWidth_eq _).trans (off_bits hv.offsetLt)
  · exact (BitVec.setWidth_eq _).trans (idx_bits hv.idxEq)

theorem cbw_off {offset : Nat} (h : offset < 65536) :
    cbwSpec 64 (BitVec.setWidth 32 (BitVec.ofNat 64 offset) <<< 4) = BitVec.ofNat 64 (16 * offset) := by
  have hv : (BitVec.setWidth 32 (BitVec.ofNat 64 offset) <<< 4).toNat = 16 * offset := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have : offset % 2 ^ 64 % 2 ^ 32 = offset := by omega
    rw [this]; omega
  unfold cbwSpec
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide, hv]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hv, BitVec.toNat_ofNat]

theorem base_eq {g : Meta} {p : BitVec 64} {offset : Nat}
    (h : p = g.group + 16 + BitVec.ofNat 64 (16 * offset)) :
    p - BitVec.ofNat 64 (16 * offset) - 16 = g.group := by
  rw [h]; bv_omega

theorem toInt32_small {x : BitVec 32} (h : x.toNat < 2 ^ 31) : x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [show 2 * x.toNat < 2 ^ 32 by omega, ↓reduceIte]

theorem small32 {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

theorem lastIdx_bits (w : BitVec 64) :
    (BitVec.setWidth 32 (w.setWidth 8) &&& 31).toNat = w.toNat % 32 := by
  rw [BitVec.toNat_and]
  change (BitVec.setWidth 32 (w.setWidth 8)).toNat &&& (2 ^ 5 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem idx32 {idx : Nat} (h : idx < 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 idx)).toNat = idx := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem sc32_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 (mergeGPR 16
      (BitVec.setWidth 16 (BitVec.setWidth 32 (w.setWidth 16)) >>> 6)
      (BitVec.setWidth 64 (BitVec.setWidth 32 (w.setWidth 16)))) &&& 63).toNat =
      w.toNat / 64 % 64 := by
  rw [BitVec.toNat_and]
  change (BitVec.setWidth 32 _).toNat &&& (2 ^ 6 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  simp only [mergeGPR, show (16 : Nat) ≠ 32 by decide, ↓reduceIte, X86.Runtime.setSlice,
    show (16 : Nat) ≠ 0 by decide, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, Nat.pow_zero, Nat.mod_one, Nat.shiftLeft_zero, Nat.zero_add]
  have h1 : ∀ a b : Nat, (a >>> 16 <<< 16 ||| 0 ||| b) % 2 ^ 64 % 2 ^ 32 % 2 ^ 6 = b % 2 ^ 6 := by
    intro a b
    rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide), Nat.or_zero,
      Nat.or_mod_two_pow, Nat.shiftLeft_eq]
    have : a >>> 16 * 2 ^ 16 % 2 ^ 6 = 0 := by generalize a >>> 16 = c; omega
    rw [this, Nat.zero_or]
  rw [h1]
  have hw := w.isLt
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem sc_bits (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (mergeGPR 16
      (BitVec.setWidth 16 (BitVec.setWidth 32 (w.setWidth 16)) >>> 6)
      (BitVec.setWidth 64 (BitVec.setWidth 32 (w.setWidth 16)))) &&& 63) =
      BitVec.ofNat 64 (w.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, sc32_toNat, BitVec.toNat_ofNat]

theorem sc8_bits (w : BitVec 64) :
    BitVec.setWidth 8 (BitVec.setWidth 32 (mergeGPR 16
      (BitVec.setWidth 16 (BitVec.setWidth 32 (w.setWidth 16)) >>> 6)
      (BitVec.setWidth 64 (BitVec.setWidth 32 (w.setWidth 16)))) &&& 63) =
      BitVec.ofNat 8 (w.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, sc32_toNat, BitVec.toNat_ofNat]

theorem ja47 {S : Nat} (h : S < 64) :
    (!((cmpSpec (BitVec.ofNat 8 S) 47).CF || (cmpSpec (BitVec.ofNat 8 S) 47).ZF)) =
      decide (47 < S) := by
  rw [X86Proofs.Refine.cmpSpec_CF, cmpSpec_ZF]
  have hS : (BitVec.ofNat 8 S).toNat = S := by rw [BitVec.toNat_ofNat]; omega
  have h47 : (47 : BitVec 8).toNat = 47 := rfl
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
    ne_eq, ← BitVec.toNat_inj, hS, h47, decide_eq_true_eq]
  omega

theorem sizeClass_le (sc : Nat) : sizeClass sc ≤ 8191 := by
  rcases Nat.lt_or_ge sc 48 with h | h
  · exact (by decide : ∀ s, s < 48 → sizeClass s ≤ 8191) sc h
  · unfold sizeClass
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [sizeClasses]; omega)]
    simp

theorem scaddr {sc : Nat} (h : sc < 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) &&& 63) <<< 1 =
      BitVec.ofNat 64 (2 * sc) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (63 : BitVec 32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem w16_64 (n : Nat) (h : n < 65536) : BitVec.setWidth 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem small_32 {n : Nat} (h : n < 2 ^ 31) : (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem small16_32 {n : Nat} (h : n < 65536) : (BitVec.setWidth 32 (BitVec.ofNat 16 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- `jle` after `cmp x, y` of values below `2^31`. -/
theorem jle_small {x y : BitVec 32} (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    ((cmpSpec x y).ZF || (cmpSpec x y).SF != (cmpSpec x y).OF) = decide (x.toNat ≤ y.toNat) := by
  rw [cmpSpec_ZF, X86Proofs.Refine.cmpSpec_lt, X86Proofs.Refine.beq_or_toInt_lt,
    toInt32_small hx, toInt32_small hy]
  simp only [Int.ofNat_le]

theorem pageMask_toNat (w : BitVec 64) :
    (w &&& 0xfffffffffffff000).toNat = 4096 * (w.toNat / 4096) := by
  rw [BitVec.toNat_and, show (0xfffffffffffff000 : BitVec 64).toNat = 2 ^ 64 - 4096 from rfl]
  have hw := w.isLt
  have := pageMask_nat (w.toNat / 4096) (w.toNat % 4096) (Nat.mod_lt _ (by decide)) (by omega)
  rwa [Nat.div_add_mod] at this

theorem not_bits_zero (w : BitVec 64) (h : w.toNat / 64 % 64 = 63) :
    BitVec.setWidth 16 (~~~BitVec.setWidth 32 (BitVec.setWidth 64 (w.setWidth 16))) &&& 4032 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_not]
  by_cases hm : 6 ≤ i ∧ i < 12
  · have hb : w.getLsbD i = true := by
      have e0 : w.toNat / 64 % 64 = w.toNat / 2 ^ 6 % 2 ^ 6 := rfl
      have e : (w.toNat / 64 % 64).testBit (i - 6) = w.toNat.testBit i := by
        rw [e0, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show i - 6 + 6 = i by omega]
        simp [show i - 6 < 6 by omega]
      rw [BitVec.getLsbD, ← e, h]
      exact (by decide : ∀ j, j < 6 → Nat.testBit 63 j = true) _ (by omega)
    simp only [hi, show i < 32 by omega, show i < 64 by omega, decide_true, hb, Bool.true_and,
      Bool.not_true, Bool.false_and]
    simp
  · have h0 := (by decide : ∀ i, i < 16 → ¬(6 ≤ i ∧ i < 12) → (4032#16).getLsbD i = false)
      i hi hm
    simp [h0]

theorem maplen_bits (w : BitVec 64) (h : w.toNat / 4096 ≠ 0) :
    ((w &&& 0xfffffffffffff000) >>> 4 - 1).toNat = w.toNat / 4096 * 256 - 1 := by
  have hw := w.isLt
  have h1 : ((w &&& 0xfffffffffffff000) >>> 4).toNat = w.toNat / 4096 * 256 := by
    rw [BitVec.toNat_ushiftRight, pageMask_toNat, Nat.shiftRight_eq_div_pow]; omega
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; change 1 ≤ _; omega), h1]
  rfl

private theorem b7_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h7 : Value.get 64 v[7] = p)
    (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 7 Fn.get_meta.b7 v m).blockStep image = .next (atBlock 9 Fn.get_meta.b9 v' m) ∧
      GKeep v v' ∧ Value.get 64 v'[0] = g.addr ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b7_eval]
  simp only [h7, h6, cbw_off hv.offsetLt, base_eq hv.base, hv.backPtr.1, hv.backPtr.2,
    hv.memPtr.1, hv.memPtr.2, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    BitVec.setWidth_eq _, rfl, rfl, rfl⟩

private theorem b9_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 idx) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 9 Fn.get_meta.b9 v m).blockStep image = .next (atBlock 11 Fn.get_meta.b11 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  have hr : Readable m (g.addr + 32) 1 := readable_le hv.word64.1 (by decide)
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b9_eval]
  simp only [h0, h2, hr, hv.word8, ↓reduceIte, X86Proofs.Refine.cmpSpec_ge]
  rw [ite_eq_left (by
    rw [decide_eq_true_eq, toInt32_small (by rw [idx32 hidx]; omega),
      toInt32_small (by rw [lastIdx_bits]; omega), idx32 hidx, lastIdx_bits]
    have := hv.idxLe; unfold Meta.lastIdx at this; omega)]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem bitOffset_idx {idx : Nat} (h : idx < 32) :
    bitOffset (BitVec.setWidth 32 (BitVec.ofNat 64 idx)) = idx := by
  unfold bitOffset; rw [idx32 h]; omega

private theorem b11_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h8 : Value.get 64 v[8] = BitVec.ofNat 64 idx) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 11 Fn.get_meta.b11 v m).blockStep image =
        .next (atBlock 13 Fn.get_meta.b13 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b11_eval]
  simp only [h0, h8, hv.availF.1, hv.availF.2, bitOffset_idx hidx, hv.availClear, Bool.not_false,
    ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem b13_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h8 : Value.get 64 v[8] = BitVec.ofNat 64 idx) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 13 Fn.get_meta.b13 v m).blockStep image =
        .next (atBlock 15 Fn.get_meta.b15 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b13_eval]
  simp only [h0, h8, hv.freedF.1, hv.freedF.2, bitOffset_idx hidx, hv.freedClear, Bool.not_false,
    ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem pc40 : place_get_meta.pc Fn.get_meta.code 40 + 7 +
    BitVec.signExtend 64 (place_get_meta.rel32 Fn.get_meta.code 0) = ctxAddr := by decide +kernel

private theorem pc51 : place_get_meta.pc Fn.get_meta.code 51 + 7 +
    BitVec.signExtend 64 (place_get_meta.rel32 Fn.get_meta.code 1) = sizeClassesAddr := by
  decide +kernel

private theorem b15_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 15 Fn.get_meta.b15 v m).blockStep image =
        .next (atBlock 17 Fn.get_meta.b17 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b15_eval]
  simp only [h0, pc40, hv.ctxSecret.1, hv.ctxSecret.2, hv.area.1, hv.area.2, cmpSpec_ZF,
    beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem b17_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 17 Fn.get_meta.b17 v m).blockStep image =
        .next (if g.sc < 48 then atBlock 18 Fn.get_meta.b18 v' m
               else atBlock 22 Fn.get_meta.b22 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧
      Value.get 64 v'[1] = BitVec.ofNat 64 g.sc ∧
      Value.get 64 v'[7] = BitVec.setWidth 64 (g.word.setWidth 16) := by
  have hr : Readable m (g.addr + 32) 2 := readable_le hv.word64.1 (by decide)
  have hS : g.word.toNat / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b17_eval]
  simp only [h0, hr, hv.word16, sc8_bits, sc_bits, ↓reduceIte, ja47 hS]
  have hsc' : (47 < g.word.toNat / 64 % 64) ↔ ¬ g.sc < 48 := by unfold Meta.sc; omega
  by_cases hsc : g.sc < 48
  · simp only [show decide (47 < g.word.toNat / 64 % 64) = false by simpa [hsc'] using hsc,
      Bool.false_eq_true, ↓reduceIte, hsc]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      BitVec.setWidth_eq _, BitVec.setWidth_eq _⟩
  · simp only [show decide (47 < g.word.toNat / 64 % 64) = true by simpa [hsc'] using hsc,
      ↓reduceIte, hsc]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      BitVec.setWidth_eq _, BitVec.setWidth_eq _⟩

private theorem b18_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h1 : Value.get 64 v[1] = BitVec.ofNat 64 g.sc)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 idx) (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset)
    (hsc : g.sc < 48) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 18 Fn.get_meta.b18 v m).blockStep image =
        .next (atBlock 20 Fn.get_meta.b20 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧
      Value.get 64 v'[1] = BitVec.ofNat 64 (sizeClass g.sc) := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  have hsz := sizeClass_le g.sc
  obtain ⟨hlo, -⟩ := hv.classRange hsc
  have hoff := hv.offsetLt
  obtain ⟨hcr, hcl⟩ := hv.classes g.sc hsc
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b18_eval]
  simp only [h1, h2, h6, pc51, scaddr (show g.sc < 64 by omega), hcr, hcl, ↓reduceIte]
  have hx : (BitVec.setWidth 32 (BitVec.ofNat 16 (sizeClass g.sc)) * BitVec.setWidth 32
      (BitVec.ofNat 64 idx)).toNat = sizeClass g.sc * idx := by
    rw [BitVec.toNat_mul, small16_32 (by omega), small_32 (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [jle_small (by rw [hx]; omega) (by rw [small_32 (by omega)]; omega), hx, small_32 (by omega)]
  simp only [show sizeClass g.sc * idx ≤ offset from hlo, decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    (BitVec.setWidth_eq _).trans (w16_64 _ (by omega))⟩

private theorem b20_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData)
    (h1 : Value.get 64 v[1] = BitVec.ofNat 64 (sizeClass g.sc))
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 idx) (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset)
    (hsc : g.sc < 48) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 20 Fn.get_meta.b20 v m).blockStep image =
        .next (atBlock 24 Fn.get_meta.b24 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[6] = v[6] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  have hsz := sizeClass_le g.sc
  obtain ⟨-, hhi⟩ := hv.classRange hsc
  have hoff := hv.offsetLt
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b20_eval]
  simp only [h1, h2, h6]
  have hx : ((BitVec.setWidth 32 (BitVec.ofNat 64 idx) + 1) * BitVec.setWidth 32
      (BitVec.ofNat 64 (sizeClass g.sc))).toNat = (idx + 1) * sizeClass g.sc := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, small_32 (by omega), small_32 (by omega)]
    change ((idx + 1 % 2 ^ 32) % 2 ^ 32 * sizeClass g.sc) % 2 ^ 32 = _
    rw [show (idx + 1 % 2 ^ 32) % 2 ^ 32 = idx + 1 by omega]
    exact Nat.mod_eq_of_lt (by
      have : (idx + 1) * sizeClass g.sc ≤ 32 * 8191 := Nat.mul_le_mul (by omega) hsz
      omega)
  rw [jle_small (by rw [hx]; have : (idx + 1) * sizeClass g.sc ≤ 32 * 8191 :=
      Nat.mul_le_mul (by omega) hsz; omega) (by rw [small_32 (by omega)]; omega), hx,
    small_32 (by omega)]
  simp only [show ¬ ((idx + 1) * sizeClass g.sc ≤ offset) by rw [Nat.mul_comm]; omega,
    decide_false, Bool.not_false, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem b22_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData)
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 (g.word.setWidth 16))
    (hsc : ¬ g.sc < 48) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 22 Fn.get_meta.b22 v m).blockStep image =
        .next (atBlock 24 Fn.get_meta.b24 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[6] = v[6] := by
  have h63 : g.word.toNat / 64 % 64 = 63 := by
    rcases hv.scOk with h | h
    · exact absurd h hsc
    · exact h
  have hz : (testFlags (BitVec.setWidth 16 (~~~BitVec.setWidth 32 (Value.get 64 v[7])) &&& 4032)).ZF.getD
      false = true := by
    change ((BitVec.setWidth 16 (~~~BitVec.setWidth 32 (Value.get 64 v[7])) &&& 4032) == 0) = true
    rw [h7, not_bits_zero _ h63]; rfl
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b22_eval]
  simp only [hz, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem b24_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 24 Fn.get_meta.b24 v m).blockStep image =
        .next (if g.maplen = 0 then atBlock 27 Fn.get_meta.b27 v' m
               else atBlock 25 Fn.get_meta.b25 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] ∧ v'[6] = v[6] := by
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b24_eval]
  simp only [h0, hv.word64.1, hv.word64.2, ↓reduceIte]
  have hc : ((cmpSpec g.word 4095).CF || (cmpSpec g.word 4095).ZF) = decide (g.maplen = 0) := by
    rw [X86Proofs.Refine.cmpSpec_CF, cmpSpec_ZF, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj,
      show (4095 : BitVec 64).toNat = 4095 from rfl]
    unfold Meta.maplen
    omega
  rw [hc]
  by_cases hm : g.maplen = 0
  all_goals
    simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem b25_step {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat}
    {hdr : BitVec 8} (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset) (hm : g.maplen ≠ 0)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 25 Fn.get_meta.b25 v m).blockStep image =
        .next (atBlock 27 Fn.get_meta.b27 v' m) ∧
      GKeep v v' ∧ v'[0] = v[0] := by
  have hoff := hv.offsetLt
  have hin := hv.inMap hm
  have hse : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 offset)) =
      BitVec.ofNat 64 offset := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide, small_32 (by omega)]; simp; omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, small_32 (by omega), BitVec.toNat_ofNat]
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b25_eval]
  simp only [h0, h6, hv.word64.1, hv.word64.2, hse, X86Proofs.Refine.cmpSpec_CF, ↓reduceIte]
  simp only [maplen_bits _ hm, BitVec.toNat_ofNat]
  simp only [show ¬ (g.word.toNat / 4096 * 256 - 1 < offset % 2 ^ 64) by
    unfold Meta.maplen at hin; omega, decide_false, Bool.not_false, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_get_meta, Fn.get_meta.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

private theorem b27_step (v : Regs) (m : KernelData)
    (hr : Readable m (Value.get 64 v[4]) 8)
    (hlt : (memLoad m (Value.get 64 v[4]) 64).toNat < Memory.userLimit) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      (atBlock 27 Fn.get_meta.b27 v m).blockStep image = .done o ∧
      o.store = m ∧ o.tag = some ⟨64, memLoad m (Value.get 64 v[4]) 64⟩ ∧
      Value.get 64 o.values[4] = Value.get 64 v[4] + 8 ∧ o.values[0] = v[0] ∧
      o.values[3] = v[3] ∧ o.values[5] = v[5] ∧ o.values[12] = v[12] ∧ o.values[13] = v[13] ∧
      o.values[14] = v[14] ∧ o.values[15] = v[15] ∧ savedControls o.values = savedControls v ∧
      o.values[9] = v[9] ∧ o.values[10] = v[10] ∧ o.values[11] = v[11] := by
  rw [Thread.blockStep_enter func_get_meta, Fn.get_meta.b27_eval]
  simp only [hr, hlt, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨rfl, rfl, BitVec.setWidth_eq _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The end of the run, at `b27` (`ret`). -/
private theorem finish {c : GetMetaCtx} (hret : c.call.Returnable) (v : Regs) (m : KernelData)
    (hm : m = c.call.mem) (hk : GKeep c.call.args v) (h0 : Value.get 64 v[0] = c.g.addr) :
    ∃ o, ExecWithin image 1 (atBlock 27 Fn.get_meta.b27 v m) o ∧ getMetaSpec.post c o := by
  subst hm
  obtain ⟨⟨k3, k4, k5, k12, k13, k14, k15, k53⟩, k9, k10, k11⟩ := hk
  have hrsp : Value.get 64 v[4] = c.call.rsp := by
    show Value.get 64 v[4] = Value.get 64 c.call.args[4]; rw [k4]
  obtain ⟨o, hstep, hstore, htag, ho4, ho0, ho3, ho5, ho12, ho13, ho14, ho15, ho53, ho9, ho10,
    ho11⟩ := b27_step v c.call.mem (by rw [hrsp]; exact hret.1) (by rw [hrsp]; exact hret.2)
  refine ⟨o, ExecWithin.doneAt func_get_meta hstep (by decide), ⟨?_, ?_, ?_⟩, hstore, ?_, ?_, ?_, ?_⟩
  · rw [htag, hrsp]; rfl
  · rw [word, ho4, k4]; rfl
  · simp only [CalleeSavedKept, word]
    rw [ho3, ho5, ho12, ho13, ho14, ho15, ho53, k3, k5, k12, k13, k14, k15, k53]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show Value.get 64 o.values[0] = _; rw [ho0, h0]
  · rw [ho9, k9]
  · rw [ho10, k10]
  · rw [ho11, k11]

/-- From `b24` (the `maplen` check) to the return. -/
private theorem from24 {c : GetMetaCtx} (hret : c.call.Returnable) (v : Regs)
    (hk : GKeep c.call.args v) (h0 : Value.get 64 v[0] = c.g.addr)
    (h6 : Value.get 64 v[6] = BitVec.ofNat 64 c.offset)
    (hv : SlotView c.call.mem c.secret c.g (word c.call.args 7) c.idx c.offset c.hdr) :
    ∃ o, ExecWithin image 17 (atBlock 24 Fn.get_meta.b24 v c.call.mem) o ∧ getMetaSpec.post c o := by
  obtain ⟨v', s24, k', e0, e6⟩ := b24_step v c.call.mem h0 hv
  by_cases hm : c.g.maplen = 0
  · rw [ite_eq_left hm] at s24
    obtain ⟨o, hex, hpost⟩ := finish hret v' c.call.mem rfl (hk.trans k') (by rw [e0]; exact h0)
    exact ⟨o, (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s24 hex).mono
      (by omega), hpost⟩
  · rw [ite_eq_right hm] at s24
    obtain ⟨v'', s25, k'', e0'⟩ := b25_step v' c.call.mem (by rw [e0]; exact h0)
      (by rw [e6]; exact h6) hm hv
    obtain ⟨o, hex, hpost⟩ := finish hret v'' c.call.mem rfl ((hk.trans k').trans k'')
      (by rw [e0', e0]; exact h0)
    exact ⟨o, (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s24
      (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s25 hex)).mono (by omega),
      hpost⟩

/-- From `b17` (the class checks) to the return. -/
private theorem from17 {c : GetMetaCtx} (hret : c.call.Returnable) (v : Regs)
    (hk : GKeep c.call.args v) (h0 : Value.get 64 v[0] = c.g.addr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.idx)
    (h6 : Value.get 64 v[6] = BitVec.ofNat 64 c.offset)
    (hv : SlotView c.call.mem c.secret c.g (word c.call.args 7) c.idx c.offset c.hdr) :
    ∃ o, ExecWithin image 41 (atBlock 17 Fn.get_meta.b17 v c.call.mem) o ∧ getMetaSpec.post c o := by
  obtain ⟨v8, s17, k8, e0_8, e2_8, e6_8, h1_8, h7_8⟩ := b17_step v c.call.mem h0 hv
  have h0_8 : Value.get 64 v8[0] = c.g.addr := by rw [e0_8]; exact h0
  have h2_8 : Value.get 64 v8[2] = BitVec.ofNat 64 c.idx := by rw [e2_8]; exact h2
  have h6_8 : Value.get 64 v8[6] = BitVec.ofNat 64 c.offset := by rw [e6_8]; exact h6
  by_cases hsc : c.g.sc < 48
  · rw [ite_eq_left hsc] at s17
    obtain ⟨v9, s18, k9, e0_9, e2_9, e6_9, h1_9⟩ := b18_step v8 c.call.mem h1_8 h2_8 h6_8 hsc hv
    obtain ⟨v10, s20, k10, e0_10, e6_10⟩ := b20_step v9 c.call.mem h1_9
      (by rw [e2_9]; exact h2_8) (by rw [e6_9]; exact h6_8) hsc hv
    obtain ⟨o, hex, hpost⟩ := from24 hret v10 (((hk.trans k8).trans k9).trans k10)
      (by rw [e0_10, e0_9]; exact h0_8) (by rw [e6_10, e6_9]; exact h6_8) hv
    exact ⟨o, (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s17
      (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s18
        (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s20 hex))).mono
      (by omega), hpost⟩
  · rw [ite_eq_right hsc] at s17
    obtain ⟨v9, s22, k9, e0_9, e6_9⟩ := b22_step v8 c.call.mem h7_8 hsc hv
    obtain ⟨o, hex, hpost⟩ := from24 hret v9 ((hk.trans k8).trans k9)
      (by rw [e0_9]; exact h0_8) (by rw [e6_9]; exact h6_8) hv
    exact ⟨o, (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s17
      (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s22 hex)).mono
      (by omega), hpost⟩

end GetMeta

/-- Instruction steps of `get_meta` on a slot pointer: the 12 blocks of the longest path, counted at 8 each, and slack. -/
def getMetaBound : Nat := 100

open GetMeta in
/-- **`get_meta` returns the meta of an occupied slot's pointer, within `getMetaBound` steps,
keeping memory, the ABI frame and R9-R11; no `hlt` is reached.** -/
theorem get_meta_within :
    SatisfiesWithin image "get_meta" getMetaSpec (fun _ => getMetaBound) := by
  rintro c args m ⟨⟨rfl, rfl⟩, hret, hv⟩
  have hent : Thread.enterFn image "get_meta" c.call.args c.call.mem [] =
      some (atBlock 0 Fn.get_meta.b0 c.call.args c.call.mem) := by
    simp [Thread.enterFn_of_func func_get_meta, Fn.get_meta.ir]; rfl
  obtain ⟨v1, s0, k1, e7_1⟩ := b0_step c.call.args c.call.mem hv.aligned
  have h7_1 : Value.get 64 v1[7] = word c.call.args 7 := by rw [e7_1]; rfl
  obtain ⟨v2, s2, k2, e7_2, h2_2, h6_2, h8_2⟩ := b2_step v1 c.call.mem h7_1 hv
  obtain ⟨v3, s7, k3, h0_3, e2_3, e6_3, e8_3⟩ := b7_step v2 c.call.mem
    (by rw [e7_2]; exact h7_1) h6_2 hv
  obtain ⟨v4, s9, k4, e0_4, e2_4, e6_4, e8_4⟩ := b9_step v3 c.call.mem h0_3
    (by rw [e2_3]; exact h2_2) hv
  have h0_4 : Value.get 64 v4[0] = c.g.addr := by rw [e0_4]; exact h0_3
  have h8_4 : Value.get 64 v4[8] = BitVec.ofNat 64 c.idx := by rw [e8_4, e8_3]; exact h8_2
  obtain ⟨v5, s11, k5, e0_5, e2_5, e6_5, e8_5⟩ := b11_step v4 c.call.mem h0_4 h8_4 hv
  obtain ⟨v6, s13, k6, e0_6, e2_6, e6_6, -⟩ := b13_step v5 c.call.mem
    (by rw [e0_5]; exact h0_4) (by rw [e8_5]; exact h8_4) hv
  obtain ⟨v7, s15, k7, e0_7, e2_7, e6_7, -⟩ := b15_step v6 c.call.mem
    (by rw [e0_6, e0_5]; exact h0_4) hv
  obtain ⟨o, hex, hpost⟩ := from17 hret v7
    ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7)
    (by rw [e0_7, e0_6, e0_5]; exact h0_4)
    (by rw [e2_7, e2_6, e2_5, e2_4, e2_3]; exact h2_2)
    (by rw [e6_7, e6_6, e6_5, e6_4, e6_3]; exact h6_2) hv
  refine ⟨_, o, hent, ?_, hpost⟩
  exact (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s0
    (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s2
      (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s7
        (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s9
          (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s11
            (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s13
              (ExecWithin.step func_get_meta (N := 8) (by decide) (by decide) s15 hex))))))).mono
    (by dsimp only; unfold getMetaBound; omega)

/-- Uncounted corollary (`Satisfies`). -/
theorem get_meta_satisfies : Satisfies image "get_meta" getMetaSpec :=
  get_meta_within.satisfies

#print axioms get_meta_within

end ProvableZdr.Mallocng
