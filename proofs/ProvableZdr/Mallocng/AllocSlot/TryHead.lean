import ProvableZdr.Mallocng.AllocSlot.PartialReturn
import ProvableZdr.Llama2c.Img.Evals172

/-! An empty available mask and a nonempty freed mask move the class head to its
successor. The following tests choose between activation and group expansion. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word KeptBytes)

def TryKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 8 → i ≠ 9 →
    i ≠ 10 → i ≠ 19 → w[i] = v[i]

theorem TryKeeps.trans {v w z} (h : TryKeeps v w) (k : TryKeeps w z) : TryKeeps v z :=
  fun i hi h0 h1 h2 h6 h8 h9 h10 h19 =>
    (k i hi h0 h1 h2 h6 h8 h9 h10 h19).trans (h i hi h0 h1 h2 h6 h8 h9 h10 h19)

theorem b1_empty (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 2 = g.addr) (facts : MetaFacts m g) (empty : g.avail = 0) :
    ∃ w, (blk 1 Fn.alloc_slot.b1 v m s).blockStep image = .next (blk 2 Fn.alloc_slot.b2 w m s) ∧
      word w 1 = word v 1 ∧ word w 2 = g.addr ∧ TryKeeps v w := by
  change Value.get 64 v[2] = _ at ptr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b1_eval]
  simp only [ptr, facts.avail.1, facts.avail.2, empty, Ntf.test32_zf, decide_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?index, ?ptr, ?keep⟩
  case step => alloc_slot_jump
  case index => rfl
  case ptr => exact ptr
  case keep => alloc_slot_regs

theorem b2_freed (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 2 = g.addr) (facts : MetaFacts m g) (nz : g.freed ≠ 0) :
    ∃ w, (blk 2 Fn.alloc_slot.b2 v m s).blockStep image = .next (blk 3 Fn.alloc_slot.b3 w m s) ∧
      word w 1 = word v 1 ∧ word w 6 = g.next ∧ TryKeeps v w := by
  change Value.get 64 v[2] = _ at ptr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b2_eval]
  simp only [ptr, facts.freed.1, facts.next.1, facts.freed.2, facts.next.2, Ntf.test32_zf,
    decide_eq_false nz, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?index, ?next, ?keep⟩
  case step => alloc_slot_jump
  case index => rfl
  case next => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

theorem b3_head (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (cls : sc < 48) (ctx : word v 15 = ctxAddr) (index : word v 1 = BitVec.ofNat 64 sc + 10)
    (wr : Writable image.code m (activeAddr sc) 8) :
    ∃ w, (blk 3 Fn.alloc_slot.b3 v m s).blockStep image = .next
      (blk 4 Fn.alloc_slot.b4 w (memStore m (activeAddr sc) (word v 6)) s) ∧
      word w 6 = word v 6 ∧ TryKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[1] = _ at index
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b3_eval]
  simp only [ctx, index, (active_index sc cls).2, wr, ↓reduceIte]
  refine ⟨?_, ?step, ?ptr, ?keep⟩
  case step => alloc_slot_jump
  case ptr => rfl
  case keep => alloc_slot_regs

private theorem lastMask (g : Meta) : (2 : BitVec 32) <<< shiftCount 32 (g.word.setWidth 8) - 1 = allMask32 g := by
  rw [Ntf.shiftCount32]
  unfold allMask32 Meta.lastIdx
  have index : (g.word.setWidth 8).toNat % 32 = g.word.toNat % 32 := by
    simp only [BitVec.toNat_setWidth, show 2 ^ 8 = 256 by decide]
    omega
  rw [index]
  rfl

theorem b4_mask (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 6 = g.addr) (facts : MetaFacts m g) :
    ∃ w, (blk 4 Fn.alloc_slot.b4 v m s).blockStep image =
      .next (if g.freed = allMask32 g then blk 23 Fn.alloc_slot.b23 w m s else blk 5 Fn.alloc_slot.b5 w m s) ∧
      word w 6 = g.addr ∧ word w 2 = g.freed.setWidth 64 ∧
      word w 1 = (g.word.setWidth 8).setWidth 64 ∧ TryKeeps v w := by
  change Value.get 64 v[6] = _ at ptr
  have rd : Readable m (g.addr + 32) 1 := facts.word.1.sub (Nat.le_refl _) (by omega)
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b4_eval]
  simp only [ptr, rd, facts.word8, facts.freed.1, facts.freed.2, lastMask, cmpSpec_ZF, ↓reduceIte]
  by_cases full : g.freed = allMask32 g
  · simp only [beq_iff_eq.mpr full, ite_eq_left full, ↓reduceIte]
    refine ⟨?_, ?step, ?addr, ?mask, ?packed, ?keep⟩
    case step => alloc_slot_jump
    case addr => exact ptr
    case mask => exact BitVec.setWidth_eq _
    case packed => rfl
    case keep => alloc_slot_regs
  · simp only [beq_eq_false_iff_ne.mpr full, Bool.false_eq_true, ite_eq_right full, ↓reduceIte]
    refine ⟨?_, ?step, ?addr, ?mask, ?packed, ?keep⟩
    case step => alloc_slot_jump
    case addr => exact ptr
    case mask => exact BitVec.setWidth_eq _
    case packed => rfl
    case keep => alloc_slot_regs

private theorem byteIndex : ∀ b : BitVec 8,
    ((b.setWidth 32) &&& 31).setWidth 64 = BitVec.ofNat 64 (b.toNat % 32) := by decide +kernel

theorem b5_candidate (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 6 = g.addr) (bits : word v 2 = g.freed.setWidth 64) (facts : MetaFacts m g)
    (rd : Readable m (g.group + 8) 1) (byte : memLoad m (g.group + 8) 8 = g.activeByte) :
    ∃ w, (blk 5 Fn.alloc_slot.b5 v m s).blockStep image = .next (if g.freed &&& actMask g = 0 then blk 6 Fn.alloc_slot.b6 w m s else blk 9 Fn.alloc_slot.b9 w m s) ∧
      word w 6 = g.addr ∧ word w 8 = g.group ∧ word w 9 = BitVec.ofNat 64 g.activeIdx ∧ TryKeeps v w := by
  change Value.get 64 v[6] = _ at ptr
  change Value.get 64 v[2] = _ at bits
  have mask : (2 : BitVec 32) <<< shiftCount 32 g.activeByte - 1 = actMask g := by rw [Ntf.shiftCount32]; rfl
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b5_eval]
  simp only [ptr, bits, facts.group.1, facts.group.2, rd, byte, mask, setWidth_32, byteIndex,
    X86Proofs.Refine.testFlags_ZF, ↓reduceIte]
  by_cases empty : g.freed &&& actMask g = 0
  · have test : (actMask g &&& g.freed == 0) = true := beq_iff_eq.mpr (BitVec.and_comm _ _ |>.trans empty)
    simp only [test, Bool.not_true, Bool.false_eq_true, ite_eq_left empty, ↓reduceIte]
    refine ⟨?_, ?step, ?ptr, ?group, ?idx, ?keep⟩
    case step => alloc_slot_jump
    case ptr => exact ptr
    case group => exact BitVec.setWidth_eq _
    case idx => exact BitVec.setWidth_eq _
    case keep => alloc_slot_regs
  · have nonzero : actMask g &&& g.freed ≠ 0 := BitVec.and_comm _ _ ▸ empty
    simp only [beq_eq_false_iff_ne.mpr nonzero, Bool.not_false, ite_eq_right empty, ↓reduceIte]
    refine ⟨?_, ?step, ?ptr, ?group, ?idx, ?keep⟩
    case step => alloc_slot_jump
    case ptr => exact ptr
    case group => exact BitVec.setWidth_eq _
    case idx => exact BitVec.setWidth_eq _
    case keep => alloc_slot_regs

theorem b6_alone (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 6 = g.addr) (facts : MetaFacts m g) (alone : g.next = g.addr) :
    ∃ w, (blk 6 Fn.alloc_slot.b6 v m s).blockStep image = .next (blk 25 Fn.alloc_slot.b25 w m s) ∧
      word w 10 = g.addr ∧ word w 8 = word v 8 ∧ word w 9 = word v 9 ∧ TryKeeps v w := by
  change Value.get 64 v[6] = _ at ptr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b6_eval]
  simp only [ptr, facts.next.1, facts.next.2, alone, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?ptr, ?group, ?index, ?keep⟩
  case step => alloc_slot_jump
  case ptr => exact BitVec.setWidth_eq _
  case group => rfl
  case index => rfl
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
