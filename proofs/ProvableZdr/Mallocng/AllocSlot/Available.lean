import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.Inv
import ProvableZdr.Llama2c.Img.Evals172
import ProvableZdr.Llama2c.Img.Evals177
import X86Proofs.Refine.Lemma.Norm

/-! The fast `try_avail` path. Block 31 removes the lowest available bit. Block 32
decodes its index with the frozen de Bruijn table before the common epilogue. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

/-- Isolating the low bit by two's-complement negation selects precisely `ctz mask`. -/
theorem lowBit_eq (mask : BitVec 32) (nz : mask ≠ 0) :
    -mask &&& mask = BitVec.twoPow 32 mask.ctz.toNat := by
  have lt : mask.ctz.toNat < 32 := BitVec.ctz_lt_iff_ne_zero.mpr nz
  have bit := BitVec.getLsbD_true_ctz_of_ne_zero nz
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_neg, BitVec.getLsbD_twoPow]
  by_cases before : i < mask.ctz.toNat
  · simp [BitVec.getLsbD_false_of_lt_ctz before, lt, Nat.ne_of_gt before]
  by_cases eq : i = mask.ctz.toNat
  · subst i
    have noEarlier : ¬ ∃ j < mask.ctz.toNat, mask.getLsbD j = true := by
      rintro ⟨j, hj, hit⟩
      simp [BitVec.getLsbD_false_of_lt_ctz hj] at hit
    simp [lt, noEarlier, bit]
  · have earlier : ∃ j < i, mask.getLsbD j = true := ⟨_, by omega, bit⟩
    cases mask.getLsbD i <;> simp [hi, lt, earlier, Ne.symm eq]

theorem b1_avail (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (mask : BitVec 32)
    (rd : Readable m (word v 2 + 24) 4) (load : memLoad m (word v 2 + 24) 32 = mask) (nz : mask ≠ 0) :
    ∃ u, (blk 1 Fn.alloc_slot.b1 v m s).blockStep image = .next (blk 31 Fn.alloc_slot.b31 u m s) ∧
      word u 0 = mask.setWidth 64 ∧ ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 19 → u[i] = v[i] := by
  change Readable m (Value.get 64 v[2] + 24) 4 at rd
  change memLoad m (Value.get 64 v[2] + 24) 32 = mask at load
  have ne : (mask == 0) = false := by simpa using nz
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b1_eval]
  simp only [rd, load, ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self, ne, Bool.not_false]
  refine ⟨?_, ?step, ?result, ?kept⟩
  case step => alloc_slot_jump
  case result => rfl
  case kept => alloc_slot_regs

theorem b31_avail (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (mask : BitVec 32)
    (reg : (word v 0).setWidth 32 = mask) (nz : mask ≠ 0) (wr : Writable image.code m (word v 2 + 24) 4) :
    let bit := BitVec.twoPow 32 mask.ctz.toNat
    let m' := memStore m (word v 2 + 24) (mask - bit)
    ∃ u, (blk 31 Fn.alloc_slot.b31 v m s).blockStep image = .next (blk 32 Fn.alloc_slot.b32 u m' s) ∧
      word u 1 = bit.setWidth 64 ∧ ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 19 → u[i] = v[i] := by
  dsimp only
  have lt : mask.ctz.toNat < 32 := BitVec.ctz_lt_iff_ne_zero.mpr nz
  have powNe : ∀ i, i < 32 → (BitVec.twoPow 32 i == 0) = false := by decide +kernel
  change (Value.get 64 v[0]).setWidth 32 = mask at reg
  change Writable image.code m (Value.get 64 v[2] + 24) 4 at wr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b31_eval]
  simp only [wr, reg, ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self,
    lowBit_eq mask nz, powNe _ lt, Bool.false_eq_true]
  refine ⟨?_, ?step, ?result, ?kept⟩
  case step => alloc_slot_jump
  case result => rfl
  case kept => alloc_slot_regs

private theorem debruijn_rip :
    place_alloc_slot.pc Fn.alloc_slot.code 145 + 7 +
      BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 2) = debruijnAddr := by decide +kernel

def slotHash (i : Nat) : BitVec 64 :=
  let first := BitVec.twoPow 32 i
  (((-first &&& first) * 124511785) >>> 27).setWidth 64

theorem slotHash_lookup (i : Nat) (hi : i < 32) :
    (slotHash i).toNat < 32 ∧
      ((BitVec.ofNat 8 (debruijn32.getD (slotHash i).toNat 0)).signExtend 32).setWidth 64 = BitVec.ofNat 64 i := by
  revert i
  decide +kernel

/-- The table holds its index for the isolated bit, including bit 31. -/
theorem b32_index (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (i : Nat) (hi : i < 32)
    (reg : (word v 1).setWidth 32 = BitVec.twoPow 32 i) (rd : Readable m (debruijnAddr + slotHash i) 1)
    (byte : memLoad m (debruijnAddr + slotHash i) 8 = BitVec.ofNat 8 (debruijn32.getD (slotHash i).toNat 0)) :
    ∃ u, (blk 32 Fn.alloc_slot.b32 v m s).blockStep image = .next (blk 33 Fn.alloc_slot.b33 u m s) ∧
      word u 0 = BitVec.ofNat 64 i ∧ ∀ j (hj : j < Reg.count), j ≠ 0 → j ≠ 2 → u[j] = v[j] := by
  change (Value.get 64 v[1]).setWidth 32 = _ at reg
  unfold slotHash at rd byte
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b32_eval]
  simp only [reg, debruijn_rip, rd, byte, ↓reduceIte]
  refine ⟨?_, ?step, ?result, ?kept⟩
  case step => alloc_slot_jump
  case result => exact (slotHash_lookup i hi).2
  case kept => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
