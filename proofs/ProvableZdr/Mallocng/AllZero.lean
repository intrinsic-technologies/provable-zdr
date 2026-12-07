import ProvableZdr.Mallocng.GetMeta
import ProvableZdr.Llama2c.Img.Evals204
import ProvableZdr.Llama2c.Img.Evals205
import ProvableZdr.Llama2c.Img.Evals206
import ProvableZdr.Llama2c.Img.Evals207

/-!
# `__malloc_allzerop` (mallocng `is_allzero`, `0x407ab4`, 106 instructions, 34 blocks, 11 `hlt`)

`is_allzero(p)` (`src/malloc/mallocng/malloc.c`) is `get_meta(p)` inlined, then
`g->sizeclass >= 48 || get_stride(g) < UNIT*size_classes[g->sizeclass]`: whether the slot came
from a fresh mapping that `calloc` need not clear. Its 11 `hlt` blocks are `get_meta`'s checks,
in the same order (b1, b4, b6, b8, b10, b12, b14, b16, b19, b23, b26) and ruled out by the same
`SlotView` clauses (`GetMeta.lean`'s table). The runs:

  b0 → b2 → b7 → b9 → b11 → b13 → b15 → b17 →
    class < 48: b18 → b20 → b24 → (b25 →) b27 → b28 → (b29 → (b30 →)) b33
    class 63:   b22 → b31 → (b25 → b27 →) b32 → b33

**Contract (`allzeropSpec`)**: from `SlotView`, return `allzeroValue g` (0 or 1) in RAX, keep
memory and the ABI frame, within `allzeropBound` steps.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

/-- `g->sizeclass >= 48 || get_stride(g) < UNIT*size_classes[g->sizeclass]`, as RAX. -/
def allzeroValue (g : Meta) : BitVec 64 :=
  if 48 ≤ g.sc ∨ g.stride < 16 * sizeClass g.sc then 1 else 0

/-- **`__malloc_allzerop(p)`**: from the slot view of `p`, return `allzeroValue`. -/
def allzeropSpec : FnSpec KernelData where
  Ctx := GetMetaCtx
  pre c args m := c.call.Holds args m ∧ c.call.Returnable ∧
    SlotView m c.secret c.g (word args 7) c.idx c.offset c.hdr
  post c o := c.call.Returns o ∧ o.store = c.call.mem ∧ word o.values 0 = allzeroValue c.g

namespace AllZero

open GetMeta

private noncomputable abbrev atBlock (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"__malloc_allzerop", b, 0, ⟨v, body place___malloc_allzerop, m⟩, []⟩

private theorem pc40 : place___malloc_allzerop.pc Fn.__malloc_allzerop.code 40 + 7 +
    BitVec.signExtend 64 (place___malloc_allzerop.rel32 Fn.__malloc_allzerop.code 0) = ctxAddr := by
  decide +kernel

private theorem pc51 : place___malloc_allzerop.pc Fn.__malloc_allzerop.code 51 + 7 +
    BitVec.signExtend 64 (place___malloc_allzerop.rel32 Fn.__malloc_allzerop.code 1) =
      sizeClassesAddr := by
  decide +kernel

private theorem pc89 : place___malloc_allzerop.pc Fn.__malloc_allzerop.code 89 + 7 +
    BitVec.signExtend 64 (place___malloc_allzerop.rel32 Fn.__malloc_allzerop.code 2) =
      sizeClassesAddr := by
  decide +kernel

theorem mergeGPR16_low6 (v : BitVec 16) (old : BitVec 64) :
    (BitVec.setWidth 32 (mergeGPR 16 v old) &&& 63).toNat = v.toNat % 64 := by
  rw [BitVec.toNat_and]
  change (BitVec.setWidth 32 _).toNat &&& (2 ^ 6 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  simp only [mergeGPR, show (16 : Nat) ≠ 32 by decide, ↓reduceIte, X86.Runtime.setSlice,
    show (16 : Nat) ≠ 0 by decide, BitVec.toNat_ofNat, Nat.pow_zero, Nat.mod_one,
    Nat.shiftLeft_zero, Nat.zero_add]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide), Nat.or_zero,
    Nat.or_mod_two_pow, Nat.shiftLeft_eq]
  have : old.toNat >>> 16 * 2 ^ 16 % 2 ^ 6 = 0 := by generalize old.toNat >>> 16 = c; omega
  rw [this, Nat.zero_or]

theorem sc_bits2 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (mergeGPR 16 (w.setWidth 16 >>> 6)
      (BitVec.setWidth 64 (w.setWidth 16))) &&& 63) = BitVec.ofNat 64 (w.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, mergeGPR16_low6, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

theorem sc8_bits2 (w : BitVec 64) :
    BitVec.setWidth 8 (BitVec.setWidth 32 (mergeGPR 16 (w.setWidth 16 >>> 6)
      (BitVec.setWidth 64 (w.setWidth 16))) &&& 63) = BitVec.ofNat 8 (w.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, mergeGPR16_low6, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

theorem mergeGPR8_low (b : BitVec 8) (old : BitVec 64) :
    BitVec.setWidth 8 (mergeGPR 8 b old) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  simp only [mergeGPR, show (8 : Nat) ≠ 32 by decide, ↓reduceIte, X86.Runtime.setSlice,
    show (8 : Nat) ≠ 0 by decide, BitVec.toNat_ofNat, Nat.pow_zero, Nat.mod_one,
    Nat.shiftLeft_zero, Nat.zero_add]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.or_zero, Nat.or_mod_two_pow, Nat.shiftLeft_eq]
  have : old.toNat >>> 8 * 2 ^ 8 % 2 ^ 8 = 0 := by generalize old.toNat >>> 8 = c; omega
  rw [this, Nat.zero_or]
  exact Nat.mod_eq_of_lt b.isLt

theorem lastIdx_ne (w : BitVec 64) :
    ((testFlags (w.setWidth 8 &&& 31)).ZF.getD false) = decide (w.toNat % 32 = 0) := by
  change (w.setWidth 8 &&& 31 == 0) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
  change (w.setWidth 8).toNat &&& (2 ^ 5 - 1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  omega

theorem maplen_cmp (w : BitVec 64) :
    ((cmpSpec w 4095).CF || (cmpSpec w 4095).ZF) = decide (w.toNat / 4096 = 0) := by
  rw [X86Proofs.Refine.cmpSpec_CF, cmpSpec_ZF, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj,
    show (4095 : BitVec 64).toNat = 4095 from rfl]
  omega

theorem cbw_class {sz : Nat} (h : sz ≤ 8191) :
    cbwSpec 64 (BitVec.setWidth 32 (BitVec.ofNat 16 sz) <<< 4) = BitVec.ofNat 64 (16 * sz) := by
  have hv : (BitVec.setWidth 32 (BitVec.ofNat 16 sz) <<< 4).toNat = 16 * sz := by
    rw [BitVec.toNat_shiftLeft, small16_32 (by omega), Nat.shiftLeft_eq]; omega
  unfold cbwSpec
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide, hv]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hv, BitVec.toNat_ofNat]

/-- What every block keeps (as `GetMeta.GKeep`). -/
private def AKeep (v v' : Regs) : Prop :=
  Keep v v' ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[11] = v[11]

private theorem AKeep.trans {v₁ v₂ v₃ : Regs} (h₁ : AKeep v₁ v₂) (h₂ : AKeep v₂ v₃) :
    AKeep v₁ v₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

variable {secret : BitVec 64} {g : Meta} {p : BitVec 64} {idx offset : Nat} {hdr : BitVec 8}

private theorem b0_step (v : Regs) (m : KernelData) (h : (word v 7).toNat % 16 = 0) :
    ∃ v', (atBlock 0 Fn.__malloc_allzerop.b0 v m).blockStep image =
        .next (atBlock 2 Fn.__malloc_allzerop.b2 v' m) ∧
      AKeep v v' ∧ v'[7] = v[7] := by
  have hz : (testFlags (BitVec.setWidth 8 (Value.get 64 v[7]) &&& 15)).ZF.getD false = true := by
    change ((BitVec.setWidth 8 (Value.get 64 v[7]) &&& 15) == 0) = true
    rw [low4_zero (p := Value.get 64 v[7]) h]; rfl
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b0_eval]
  simp only [hz, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

private theorem b2_step (v : Regs) (m : KernelData) (h7 : Value.get 64 v[7] = p)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 2 Fn.__malloc_allzerop.b2 v m).blockStep image =
        .next (atBlock 7 Fn.__malloc_allzerop.b7 v' m) ∧
      AKeep v v' ∧ v'[7] = v[7] ∧ Value.get 64 v'[2] = BitVec.ofNat 64 idx ∧
      Value.get 64 v'[6] = BitVec.ofNat 64 offset ∧ Value.get 64 v'[8] = BitVec.ofNat 64 idx := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b2_eval]
  simp only [h7, hv.hdr3.1, hv.hdr2.1, hv.hdr4.1, hv.hdr4.2, hv.hdr3.2, hv.hdr2.2, ↓reduceIte]
  have hz : (cmpSpec (0 : BitVec 8) 0).ZF = true := by decide
  simp only [hz, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_⟩
  · exact (BitVec.setWidth_eq _).trans (idx_bits hv.idxEq)
  · exact (BitVec.setWidth_eq _).trans (off_bits hv.offsetLt)
  · exact (BitVec.setWidth_eq _).trans (idx_bits hv.idxEq)

private theorem b7_step (v : Regs) (m : KernelData) (h7 : Value.get 64 v[7] = p)
    (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 7 Fn.__malloc_allzerop.b7 v m).blockStep image =
        .next (atBlock 9 Fn.__malloc_allzerop.b9 v' m) ∧
      AKeep v v' ∧ Value.get 64 v'[0] = g.addr ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b7_eval]
  simp only [h7, h6, cbw_off hv.offsetLt, base_eq hv.base, hv.backPtr.1, hv.backPtr.2,
    hv.memPtr.1, hv.memPtr.2, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    BitVec.setWidth_eq _, rfl, rfl, rfl⟩

private theorem b9_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 idx) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 9 Fn.__malloc_allzerop.b9 v m).blockStep image =
        .next (atBlock 11 Fn.__malloc_allzerop.b11 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  have hr : Readable m (g.addr + 32) 1 := readable_le hv.word64.1 (by decide)
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b9_eval]
  simp only [h0, h2, hr, hv.word8, ↓reduceIte]
  rw [jle_small (by rw [idx32 hidx]; omega) (by rw [lastIdx_bits]; omega), idx32 hidx,
    lastIdx_bits]
  simp only [show idx ≤ g.word.toNat % 32 from hv.idxLe, decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem b11_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h8 : Value.get 64 v[8] = BitVec.ofNat 64 idx) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 11 Fn.__malloc_allzerop.b11 v m).blockStep image =
        .next (atBlock 13 Fn.__malloc_allzerop.b13 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b11_eval]
  simp only [h0, h8, hv.availF.1, hv.availF.2, bitOffset_idx hidx, hv.availClear, Bool.not_false,
    ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem b13_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h8 : Value.get 64 v[8] = BitVec.ofNat 64 idx) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 13 Fn.__malloc_allzerop.b13 v m).blockStep image =
        .next (atBlock 15 Fn.__malloc_allzerop.b15 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧ v'[8] = v[8] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b13_eval]
  simp only [h0, h8, hv.freedF.1, hv.freedF.2, bitOffset_idx hidx, hv.freedClear, Bool.not_false,
    ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem b15_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 15 Fn.__malloc_allzerop.b15 v m).blockStep image =
        .next (atBlock 17 Fn.__malloc_allzerop.b17 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b15_eval]
  simp only [h0, pc40, hv.ctxSecret.1, hv.ctxSecret.2, hv.area.1, hv.area.2, cmpSpec_ZF,
    beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem b17_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 17 Fn.__malloc_allzerop.b17 v m).blockStep image =
        .next (if g.sc < 48 then atBlock 18 Fn.__malloc_allzerop.b18 v' m else atBlock 22 Fn.__malloc_allzerop.b22 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧
      Value.get 64 v'[1] = BitVec.ofNat 64 g.sc ∧
      Value.get 64 v'[7] = BitVec.setWidth 64 (g.word.setWidth 16) := by
  have hr : Readable m (g.addr + 32) 2 := readable_le hv.word64.1 (by decide)
  have hS : g.word.toNat / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b17_eval]
  simp only [h0, hr, hv.word16, sc8_bits, sc_bits, ↓reduceIte, ja47 hS]
  have hsc' : (47 < g.word.toNat / 64 % 64) ↔ ¬ g.sc < 48 := by unfold Meta.sc; omega
  by_cases hsc : g.sc < 48
  · simp only [show decide (47 < g.word.toNat / 64 % 64) = false by simpa [hsc'] using hsc,
      Bool.false_eq_true, ↓reduceIte, hsc]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      rfl, rfl, rfl, BitVec.setWidth_eq _, BitVec.setWidth_eq _⟩
  · simp only [show decide (47 < g.word.toNat / 64 % 64) = true by simpa [hsc'] using hsc,
      ↓reduceIte, hsc]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      rfl, rfl, rfl, BitVec.setWidth_eq _, BitVec.setWidth_eq _⟩

private theorem b18_step (v : Regs) (m : KernelData) (h1 : Value.get 64 v[1] = BitVec.ofNat 64 g.sc)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 idx) (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset)
    (hsc : g.sc < 48) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 18 Fn.__malloc_allzerop.b18 v m).blockStep image =
        .next (atBlock 20 Fn.__malloc_allzerop.b20 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[6] = v[6] ∧
      Value.get 64 v'[1] = BitVec.ofNat 64 (sizeClass g.sc) := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  have hsz := sizeClass_le g.sc
  obtain ⟨hlo, -⟩ := hv.classRange hsc
  have hoff := hv.offsetLt
  obtain ⟨hcr, hcl⟩ := hv.classes g.sc hsc
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b18_eval]
  simp only [h1, h2, h6, pc51, scaddr (show g.sc < 64 by omega), hcr, hcl, ↓reduceIte,
    X86Proofs.Refine.cmpSpec_ge]
  have hx : (BitVec.setWidth 32 (BitVec.ofNat 64 idx) * BitVec.setWidth 32
      (BitVec.ofNat 16 (sizeClass g.sc))).toNat = idx * sizeClass g.sc := by
    rw [BitVec.toNat_mul, small16_32 (by omega), small_32 (by omega)]
    exact Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; omega)
  rw [toInt32_small (by rw [hx]; rw [Nat.mul_comm]; omega), toInt32_small (by rw [small_32 (by omega)]; omega),
    hx, small_32 (by omega)]
  simp only [show ((idx * sizeClass g.sc : Nat) : Int) ≤ (offset : Int) by
    rw [Nat.mul_comm]; exact Int.ofNat_le.mpr hlo, decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, (BitVec.setWidth_eq _).trans (w16_64 _ (by omega))⟩

private theorem b20_step (v : Regs) (m : KernelData)
    (h1 : Value.get 64 v[1] = BitVec.ofNat 64 (sizeClass g.sc))
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 idx) (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset)
    (hsc : g.sc < 48) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 20 Fn.__malloc_allzerop.b20 v m).blockStep image =
        .next (atBlock 24 Fn.__malloc_allzerop.b24 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[6] = v[6] := by
  have hidx : idx < 32 := by have := hv.idxLe; unfold Meta.lastIdx at this; omega
  have hsz := sizeClass_le g.sc
  obtain ⟨-, hhi⟩ := hv.classRange hsc
  have hoff := hv.offsetLt
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b20_eval]
  simp only [h1, h2, h6, X86Proofs.Refine.cmpSpec_lt]
  have hbig : (idx + 1) * sizeClass g.sc ≤ 32 * 8191 := Nat.mul_le_mul (by omega) hsz
  have hx : ((BitVec.setWidth 32 (BitVec.ofNat 64 idx) + 1) * BitVec.setWidth 32
      (BitVec.ofNat 64 (sizeClass g.sc))).toNat = (idx + 1) * sizeClass g.sc := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, small_32 (by omega), small_32 (by omega)]
    change ((idx + 1 % 2 ^ 32) % 2 ^ 32 * sizeClass g.sc) % 2 ^ 32 = _
    rw [show (idx + 1 % 2 ^ 32) % 2 ^ 32 = idx + 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  rw [toInt32_small (by rw [small_32 (by omega)]; omega), toInt32_small (by rw [hx]; omega), hx,
    small_32 (by omega)]
  simp only [show (offset : Int) < (((idx + 1) * sizeClass g.sc : Nat) : Int) by
    exact Int.ofNat_lt.mpr (by rw [Nat.mul_comm]; omega), decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem b22_step (v : Regs) (m : KernelData)
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 (g.word.setWidth 16))
    (hsc : ¬ g.sc < 48) (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 22 Fn.__malloc_allzerop.b22 v m).blockStep image =
        .next (atBlock 31 Fn.__malloc_allzerop.b31 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[6] = v[6] := by
  have h63 : g.word.toNat / 64 % 64 = 63 := by
    rcases hv.scOk with h | h
    · exact absurd h hsc
    · exact h
  have hz : (testFlags (BitVec.setWidth 16 (~~~BitVec.setWidth 32 (Value.get 64 v[7])) &&& 4032)).ZF.getD
      false = true := by
    change ((BitVec.setWidth 16 (~~~BitVec.setWidth 32 (Value.get 64 v[7])) &&& 4032) == 0) = true
    rw [h7, not_bits_zero _ h63]; rfl
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b22_eval]
  simp only [hz, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem b24_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 24 Fn.__malloc_allzerop.b24 v m).blockStep image =
        .next (if g.maplen = 0 then atBlock 27 Fn.__malloc_allzerop.b27 v' m else atBlock 25 Fn.__malloc_allzerop.b25 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[6] = v[6] := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b24_eval]
  simp only [h0, hv.word64.1, hv.word64.2, ↓reduceIte, maplen_cmp]
  by_cases hm : g.maplen = 0
  all_goals
    simp only [show g.word.toNat / 4096 = g.maplen from rfl, hm, decide_true, decide_false,
      ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem b25_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h6 : Value.get 64 v[6] = BitVec.ofNat 64 offset) (hm : g.maplen ≠ 0)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 25 Fn.__malloc_allzerop.b25 v m).blockStep image =
        .next (atBlock 27 Fn.__malloc_allzerop.b27 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] := by
  have hoff := hv.offsetLt
  have hin := hv.inMap hm
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b25_eval]
  simp only [h0, h6, hv.word64.1, hv.word64.2, X86Proofs.Refine.cmpSpec_CF, ↓reduceIte]
  simp only [maplen_bits _ hm, BitVec.toNat_ofNat]
  simp only [show ¬ (g.word.toNat / 4096 * 256 - 1 < offset % 2 ^ 64) by
    unfold Meta.maplen at hin; omega, decide_false, Bool.not_false, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

private theorem b27_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 27 Fn.__malloc_allzerop.b27 v m).blockStep image =
        .next (if g.sc < 48 then atBlock 28 Fn.__malloc_allzerop.b28 v' m else atBlock 32 Fn.__malloc_allzerop.b32 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ Value.get 64 v'[2] = BitVec.ofNat 64 g.sc := by
  have hr : Readable m (g.addr + 32) 2 := readable_le hv.word64.1 (by decide)
  have hS : g.word.toNat / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b27_eval]
  simp only [h0, hr, hv.word16, sc8_bits2, sc_bits2, ↓reduceIte, ja47 hS]
  have hsc' : (47 < g.word.toNat / 64 % 64) ↔ ¬ g.sc < 48 := by unfold Meta.sc; omega
  by_cases hsc : g.sc < 48
  · simp only [show decide (47 < g.word.toNat / 64 % 64) = false by simpa [hsc'] using hsc,
      Bool.false_eq_true, ↓reduceIte, hsc]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, BitVec.setWidth_eq _⟩
  · simp only [show decide (47 < g.word.toNat / 64 % 64) = true by simpa [hsc'] using hsc,
      ↓reduceIte, hsc]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, BitVec.setWidth_eq _⟩

private theorem b28_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 28 Fn.__malloc_allzerop.b28 v m).blockStep image =
        .next (if g.lastIdx = 0 then atBlock 29 Fn.__malloc_allzerop.b29 v' m else atBlock 33 Fn.__malloc_allzerop.b33 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ Value.get 64 v'[1] = 0 := by
  have hr : Readable m (g.addr + 32) 1 := readable_le hv.word64.1 (by decide)
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b28_eval]
  simp only [h0, hr, hv.word8, ↓reduceIte, lastIdx_ne]
  by_cases hl : g.lastIdx = 0
  all_goals
    simp only [show g.word.toNat % 32 = g.lastIdx from rfl, hl, decide_true, decide_false,
      Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem b29_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 29 Fn.__malloc_allzerop.b29 v m).blockStep image =
        .next (if g.maplen = 0 then atBlock 33 Fn.__malloc_allzerop.b33 v' m else atBlock 30 Fn.__malloc_allzerop.b30 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b29_eval]
  simp only [h0, hv.word64.1, hv.word64.2, ↓reduceIte, maplen_cmp]
  by_cases hm : g.maplen = 0
  all_goals
    simp only [show g.word.toNat / 4096 = g.maplen from rfl, hm, decide_true, decide_false,
      ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem b30_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 g.sc) (hsc : g.sc < 48) (hm : g.maplen ≠ 0)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 30 Fn.__malloc_allzerop.b30 v m).blockStep image =
        .next (atBlock 33 Fn.__malloc_allzerop.b33 v' m) ∧
      AKeep v v' ∧
      Value.get 64 v'[1] = if g.maplen * 4096 - 16 < 16 * sizeClass g.sc then 1 else 0 := by
  have hsz := sizeClass_le g.sc
  obtain ⟨hcr, hcl⟩ := hv.classes g.sc hsc
  have hm' : g.word.toNat / 4096 ≠ 0 := hm
  have hle : (16 : BitVec 64) ≤ g.word &&& 0xfffffffffffff000 := by
    rw [BitVec.le_def, pageMask_toNat]; show 16 ≤ _; omega
  have hsub : ((g.word &&& 0xfffffffffffff000) - 16).toNat = g.maplen * 4096 - 16 := by
    rw [BitVec.toNat_sub_of_le hle, pageMask_toNat, show (16 : BitVec 64).toNat = 16 from rfl]
    unfold Meta.maplen; omega
  have h16 : 16 * sizeClass g.sc < 2 ^ 64 := by omega
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b30_eval]
  simp only [h0, h2, pc89, scaddr (show g.sc < 64 by omega), hv.word64.1, hv.word64.2, hcr, hcl,
    ↓reduceIte, cbw_class hsz, mergeGPR8_low, X86Proofs.Refine.cmpSpec_CF, hsub,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
  by_cases hlt : g.maplen * 4096 - 16 < 16 * sizeClass g.sc
  all_goals
    simp only [hlt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

private theorem b31_step (v : Regs) (m : KernelData) (h0 : Value.get 64 v[0] = g.addr)
    (hv : SlotView m secret g p idx offset hdr) :
    ∃ v', (atBlock 31 Fn.__malloc_allzerop.b31 v m).blockStep image =
        .next (if g.maplen = 0 then atBlock 32 Fn.__malloc_allzerop.b32 v' m else atBlock 25 Fn.__malloc_allzerop.b25 v' m) ∧
      AKeep v v' ∧ v'[0] = v[0] ∧ v'[6] = v[6] := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b31_eval]
  simp only [h0, hv.word64.1, hv.word64.2, ↓reduceIte, maplen_cmp]
  by_cases hm : g.maplen = 0
  all_goals
    simp only [show g.word.toNat / 4096 = g.maplen from rfl, hm, decide_true, decide_false,
      Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
        Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem b32_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 32 Fn.__malloc_allzerop.b32 v m).blockStep image =
        .next (atBlock 33 Fn.__malloc_allzerop.b33 v' m) ∧
      AKeep v v' ∧ Value.get 64 v'[1] = 1 := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b32_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_allzerop,
      Fn.__malloc_allzerop.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

private theorem b33_step (v : Regs) (m : KernelData)
    (hr : Readable m (Value.get 64 v[4]) 8)
    (hlt : (memLoad m (Value.get 64 v[4]) 64).toNat < Memory.userLimit) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      (atBlock 33 Fn.__malloc_allzerop.b33 v m).blockStep image = .done o ∧
      o.store = m ∧ o.tag = some ⟨64, memLoad m (Value.get 64 v[4]) 64⟩ ∧
      Value.get 64 o.values[4] = Value.get 64 v[4] + 8 ∧
      Value.get 64 o.values[0] = BitVec.setWidth 64 (BitVec.setWidth 32 (Value.get 64 v[1])) ∧
      o.values[3] = v[3] ∧ o.values[5] = v[5] ∧ o.values[12] = v[12] ∧ o.values[13] = v[13] ∧
      o.values[14] = v[14] ∧ o.values[15] = v[15] ∧ savedControls o.values = savedControls v := by
  rw [Thread.blockStep_enter func_allzerop, Fn.__malloc_allzerop.b33_eval]
  simp only [hr, hlt, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨rfl, rfl, BitVec.setWidth_eq _, BitVec.setWidth_eq _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem allzero_small (g : Meta) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (allzeroValue g)) = allzeroValue g := by
  unfold allzeroValue; split <;> rfl

theorem allzero_hi {g : Meta} (h : ¬ g.sc < 48) : allzeroValue g = 1 := by
  unfold allzeroValue; simp only [show 48 ≤ g.sc by omega, true_or, ↓reduceIte]

theorem allzero_full {g : Meta} (hsc : g.sc < 48) (h : g.lastIdx ≠ 0 ∨ g.maplen = 0) :
    allzeroValue g = 0 := by
  have hs : g.stride = 16 * sizeClass g.sc := by
    unfold Meta.stride; split
    · rename_i hh; omega
    · rfl
  unfold allzeroValue
  rw [hs]
  simp only [show ¬ 48 ≤ g.sc by omega, Nat.lt_irrefl, or_self, ↓reduceIte]

theorem allzero_single {g : Meta} (hsc : g.sc < 48) (hl : g.lastIdx = 0) (hm : g.maplen ≠ 0) :
    allzeroValue g = if g.maplen * 4096 - 16 < 16 * sizeClass g.sc then 1 else 0 := by
  have hs : g.stride = g.maplen * 4096 - 16 := by
    unfold Meta.stride; simp only [hl, ne_eq, hm, not_false_eq_true, and_self, ↓reduceIte]
  unfold allzeroValue
  rw [hs]
  simp only [show ¬ 48 ≤ g.sc by omega, false_or]

private theorem finish {c : GetMetaCtx} (hret : c.call.Returnable) (v : Regs) (m : KernelData)
    (hm : m = c.call.mem) (hk : AKeep c.call.args v) (h1 : Value.get 64 v[1] = allzeroValue c.g) :
    ∃ o, ExecWithin image 2 (atBlock 33 Fn.__malloc_allzerop.b33 v m) o ∧ allzeropSpec.post c o := by
  subst hm
  obtain ⟨⟨k3, k4, k5, k12, k13, k14, k15, k53⟩, -, -, -⟩ := hk
  have hrsp : Value.get 64 v[4] = c.call.rsp := by
    show Value.get 64 v[4] = Value.get 64 c.call.args[4]; rw [k4]
  obtain ⟨o, hstep, hstore, htag, ho4, ho0, ho3, ho5, ho12, ho13, ho14, ho15, ho53⟩ :=
    b33_step v c.call.mem (by rw [hrsp]; exact hret.1) (by rw [hrsp]; exact hret.2)
  refine ⟨o, ExecWithin.doneAt func_allzerop hstep (by decide), ⟨?_, ?_, ?_⟩, hstore, ?_⟩
  · rw [htag, hrsp]; rfl
  · rw [word, ho4, k4]; rfl
  · simp only [CalleeSavedKept, word]
    rw [ho3, ho5, ho12, ho13, ho14, ho15, ho53, k3, k5, k12, k13, k14, k15, k53]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show Value.get 64 o.values[0] = _; rw [ho0, h1, allzero_small]

/-- From `b27` with a class below 48. -/
private theorem from27 {c : GetMetaCtx} (hret : c.call.Returnable) (v : Regs)
    (hk : AKeep c.call.args v) (h0 : Value.get 64 v[0] = c.g.addr) (hsc : c.g.sc < 48)
    (hv : SlotView c.call.mem c.secret c.g (word c.call.args 7) c.idx c.offset c.hdr) :
    ∃ o, ExecWithin image 50 (atBlock 27 Fn.__malloc_allzerop.b27 v c.call.mem) o ∧
      allzeropSpec.post c o := by
  obtain ⟨v1, s27, k1, e0_1, h2_1⟩ := b27_step v c.call.mem h0 hv
  rw [ite_eq_left hsc] at s27
  obtain ⟨v2, s28, k2, e0_2, e2_2, h1_2⟩ := b28_step v1 c.call.mem (by rw [e0_1]; exact h0) hv
  by_cases hl : c.g.lastIdx = 0
  · rw [ite_eq_left hl] at s28
    obtain ⟨v3, s29, k3, e0_3, e1_3, e2_3⟩ := b29_step v2 c.call.mem
      (by rw [e0_2, e0_1]; exact h0) hv
    by_cases hm : c.g.maplen = 0
    · rw [ite_eq_left hm] at s29
      obtain ⟨o, hex, hpost⟩ := finish hret v3 c.call.mem rfl (((hk.trans k1).trans k2).trans k3)
        (by rw [e1_3, h1_2, allzero_full hsc (Or.inr hm)])
      exact ⟨o, ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s27
        (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s28
          (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s29 hex)))).mono (by omega), hpost⟩
    · rw [ite_eq_right hm] at s29
      obtain ⟨v4, s30, k4, h1_4⟩ := b30_step v3 c.call.mem (by rw [e0_3, e0_2, e0_1]; exact h0)
        (by rw [e2_3, e2_2]; exact h2_1) hsc hm hv
      obtain ⟨o, hex, hpost⟩ := finish hret v4 c.call.mem rfl
        ((((hk.trans k1).trans k2).trans k3).trans k4) (by rw [h1_4, allzero_single hsc hl hm])
      exact ⟨o, ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s27
        (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s28
          (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s29
            (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s30 hex))))).mono (by omega), hpost⟩
  · rw [ite_eq_right hl] at s28
    obtain ⟨o, hex, hpost⟩ := finish hret v2 c.call.mem rfl ((hk.trans k1).trans k2)
      (by rw [h1_2, allzero_full hsc (Or.inl hl)])
    exact ⟨o, ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s27
      (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s28 hex))).mono (by omega), hpost⟩

/-- From `b17` (the class checks) to the return. -/
private theorem from17 {c : GetMetaCtx} (hret : c.call.Returnable) (v : Regs)
    (hk : AKeep c.call.args v) (h0 : Value.get 64 v[0] = c.g.addr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.idx)
    (h6 : Value.get 64 v[6] = BitVec.ofNat 64 c.offset)
    (hv : SlotView c.call.mem c.secret c.g (word c.call.args 7) c.idx c.offset c.hdr) :
    ∃ o, ExecWithin image 122 (atBlock 17 Fn.__malloc_allzerop.b17 v c.call.mem) o ∧
      allzeropSpec.post c o := by
  obtain ⟨v8, s17, k8, e0_8, e2_8, e6_8, h1_8, h7_8⟩ := b17_step v c.call.mem h0 hv
  have h0_8 : Value.get 64 v8[0] = c.g.addr := by rw [e0_8]; exact h0
  have h6_8 : Value.get 64 v8[6] = BitVec.ofNat 64 c.offset := by rw [e6_8]; exact h6
  by_cases hsc : c.g.sc < 48
  · rw [ite_eq_left hsc] at s17
    obtain ⟨v9, s18, k9, e0_9, e2_9, e6_9, h1_9⟩ := b18_step v8 c.call.mem h1_8
      (by rw [e2_8]; exact h2) h6_8 hsc hv
    obtain ⟨v10, s20, k10, e0_10, e6_10⟩ := b20_step v9 c.call.mem h1_9
      (by rw [e2_9, e2_8]; exact h2) (by rw [e6_9]; exact h6_8) hsc hv
    have h0_10 : Value.get 64 v10[0] = c.g.addr := by rw [e0_10, e0_9]; exact h0_8
    obtain ⟨v11, s24, k11, e0_11, e6_11⟩ := b24_step v10 c.call.mem h0_10 hv
    have hk11 := (((hk.trans k8).trans k9).trans k10).trans k11
    by_cases hm : c.g.maplen = 0
    · rw [ite_eq_left hm] at s24
      obtain ⟨o, hex, hpost⟩ := from27 hret v11 hk11 (by rw [e0_11]; exact h0_10) hsc hv
      exact ⟨o, ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s17
        (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s18
          (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s20
            (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s24 hex))))).mono (by omega), hpost⟩
    · rw [ite_eq_right hm] at s24
      obtain ⟨v12, s25, k12, e0_12⟩ := b25_step v11 c.call.mem (by rw [e0_11]; exact h0_10)
        (by rw [e6_11, e6_10, e6_9]; exact h6_8) hm hv
      obtain ⟨o, hex, hpost⟩ := from27 hret v12 (hk11.trans k12)
        (by rw [e0_12, e0_11]; exact h0_10) hsc hv
      exact ⟨o, ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s17
        (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s18
          (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s20
            (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s24
              (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s25 hex)))))).mono (by omega),
        hpost⟩
  · rw [ite_eq_right hsc] at s17
    obtain ⟨v9, s22, k9, e0_9, e6_9⟩ := b22_step v8 c.call.mem h7_8 hsc hv
    obtain ⟨v10, s31, k10, e0_10, e6_10⟩ := b31_step v9 c.call.mem (by rw [e0_9]; exact h0_8) hv
    have hk10 := ((hk.trans k8).trans k9).trans k10
    by_cases hm : c.g.maplen = 0
    · rw [ite_eq_left hm] at s31
      obtain ⟨v11, s32, k11, h1_11⟩ := b32_step v10 c.call.mem
      obtain ⟨o, hex, hpost⟩ := finish hret v11 c.call.mem rfl (hk10.trans k11)
        (by rw [h1_11, allzero_hi hsc])
      exact ⟨o, ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s17
        (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s22
          (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s31
            (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s32 hex))))).mono (by omega), hpost⟩
    · rw [ite_eq_right hm] at s31
      obtain ⟨v11, s25, k11, e0_11⟩ := b25_step v10 c.call.mem
        (by rw [e0_10, e0_9]; exact h0_8) (by rw [e6_10, e6_9]; exact h6_8) hm hv
      obtain ⟨v12, s27, k12, -, -⟩ := b27_step v11 c.call.mem
        (by rw [e0_11, e0_10, e0_9]; exact h0_8) hv
      rw [ite_eq_right hsc] at s27
      obtain ⟨v13, s32, k13, h1_13⟩ := b32_step v12 c.call.mem
      obtain ⟨o, hex, hpost⟩ := finish hret v13 c.call.mem rfl
        (((hk10.trans k11).trans k12).trans k13) (by rw [h1_13, allzero_hi hsc])
      exact ⟨o, ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s17
        (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s22
          (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s31
            (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s25
              (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s27
                (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s32 hex))))))).mono
        (by omega), hpost⟩

end AllZero

/-- Instruction steps of `__malloc_allzerop` on a slot pointer: the 17 blocks of the longest
path, counted at 12 each, and slack. -/
def allzeropBound : Nat := 210

open AllZero GetMeta in
/-- **`__malloc_allzerop` returns `allzeroValue` for an occupied slot's pointer, within
`allzeropBound` steps, keeping memory and the ABI frame; no `hlt` is reached.** -/
theorem allzerop_within :
    SatisfiesWithin image "__malloc_allzerop" allzeropSpec (fun _ => allzeropBound) := by
  rintro c args m ⟨⟨rfl, rfl⟩, hret, hv⟩
  have hent : Thread.enterFn image "__malloc_allzerop" c.call.args c.call.mem [] =
      some (AllZero.atBlock 0 Fn.__malloc_allzerop.b0 c.call.args c.call.mem) := by
    simp [Thread.enterFn_of_func func_allzerop, Fn.__malloc_allzerop.ir]; rfl
  obtain ⟨v1, s0, k1, e7_1⟩ := AllZero.b0_step c.call.args c.call.mem hv.aligned
  have h7_1 : Value.get 64 v1[7] = word c.call.args 7 := by rw [e7_1]; rfl
  obtain ⟨v2, s2, k2, e7_2, h2_2, h6_2, h8_2⟩ := AllZero.b2_step v1 c.call.mem h7_1 hv
  obtain ⟨v3, s7, k3, h0_3, e2_3, e6_3, e8_3⟩ := AllZero.b7_step v2 c.call.mem
    (by rw [e7_2]; exact h7_1) h6_2 hv
  obtain ⟨v4, s9, k4, e0_4, e2_4, e6_4, e8_4⟩ := AllZero.b9_step v3 c.call.mem h0_3
    (by rw [e2_3]; exact h2_2) hv
  have h0_4 : Value.get 64 v4[0] = c.g.addr := by rw [e0_4]; exact h0_3
  have h8_4 : Value.get 64 v4[8] = BitVec.ofNat 64 c.idx := by rw [e8_4, e8_3]; exact h8_2
  obtain ⟨v5, s11, k5, e0_5, e2_5, e6_5, e8_5⟩ := AllZero.b11_step v4 c.call.mem h0_4 h8_4 hv
  obtain ⟨v6, s13, k6, e0_6, e2_6, e6_6, -⟩ := AllZero.b13_step v5 c.call.mem
    (by rw [e0_5]; exact h0_4) (by rw [e8_5]; exact h8_4) hv
  obtain ⟨v7, s15, k7, e0_7, e2_7, e6_7⟩ := AllZero.b15_step v6 c.call.mem
    (by rw [e0_6, e0_5]; exact h0_4) hv
  obtain ⟨o, hex, hpost⟩ := AllZero.from17 hret v7
    ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7)
    (by rw [e0_7, e0_6, e0_5]; exact h0_4)
    (by rw [e2_7, e2_6, e2_5, e2_4, e2_3]; exact h2_2)
    (by rw [e6_7, e6_6, e6_5, e6_4, e6_3]; exact h6_2) hv
  refine ⟨_, o, hent, ?_, hpost⟩
  exact ((ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s0
    (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s2
      (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s7
        (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s9
          (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s11
            (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s13
              (ExecWithin.step func_allzerop (N := 12) (by decide) (by decide) s15 hex)))))))).mono
    (by dsimp only; unfold allzeropBound; omega)

/-- Uncounted corollary (`Satisfies`). -/
theorem allzerop_satisfies : Satisfies image "__malloc_allzerop" allzeropSpec :=
  allzerop_within.satisfies

#print axioms allzerop_within

end ProvableZdr.Mallocng
