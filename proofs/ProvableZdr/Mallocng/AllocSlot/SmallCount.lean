import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.AllocSlot.GroupSize
import ProvableZdr.Llama2c.Img.Evals193
import X86Proofs.Refine.Lemma.Norm

/-! The three-column group count table for the nine smallest size classes. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

private def cell (sc col : Nat) := smallCnt.getD (3 * sc + col) 0
private def row (sc : Nat) : BitVec 64 := smallCntAddr + BitVec.ofNat 64 (3 * sc)

private theorem small_rip : place_alloc_slot.pc Fn.alloc_slot.code 608 + 7 +
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 20) = smallCntAddr := by decide +kernel

private theorem row_addr : ∀ sc, sc < 9 →
    smallCntAddr + (BitVec.ofNat 64 sc + (BitVec.ofNat 64 sc <<< 1)) = row sc := by decide +kernel

private theorem small_load {E H m} (mem : HeapMem E m H) (sc col : Nat) (hs : sc < 9) (hc : col < 3) :
    Readable m (row sc + BitVec.ofNat 64 col) 1 ∧
      memLoad m (row sc + BitVec.ofNat 64 col) 8 = BitVec.ofNat 8 (cell sc col) := by
  let i := 3 * sc + col
  have member : (⟨smallCntAddr + BitVec.ofNat 64 i, 1, BitVec.ofNat 64 (smallCnt.getD i 0)⟩ : Field) ∈ H.fields := by
    have inTable : (⟨smallCntAddr + BitVec.ofNat 64 i, 1, BitVec.ofNat 64 (smallCnt.getD i 0)⟩ : Field) ∈
        (List.range 27).map (fun j => ⟨smallCntAddr + BitVec.ofNat 64 j, 1, BitVec.ofNat 64 (smallCnt.getD j 0)⟩) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (by unfold i; omega), rfl⟩
    simp only [HeapState.fields, rodataFields, List.mem_append, inTable, or_true, true_or]
  have addr : row sc + BitVec.ofNat 64 col = smallCntAddr + BitVec.ofNat 64 i := by
    rw [row, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [addr]
  obtain ⟨r, val⟩ := mem.fields _ member
  exact ⟨r, val.trans (by simp [cell, i])⟩

private def threshold (sc col : Nat) : BitVec 64 :=
  ((((BitVec.ofNat 8 (cell sc col)).setWidth 64 <<< 2).setWidth 32)).signExtend 64

private theorem columns : ∀ sc, sc < 9 → ∀ col, col < 3 →
    (threshold sc col).toNat = 4 * cell sc col ∧
    (BitVec.ofNat 8 (cell sc col)).setWidth 64 = BitVec.ofNat 64 (cell sc col) := by decide +kernel

private theorem compareCell (sc col : Nat) (hs : sc < 9) (hc : col < 3) (usage : BitVec 64) :
    (!(cmpSpec usage (threshold sc col)).CF) = true ↔ 4 * cell sc col ≤ usage.toNat := by
  simp [Refine.cmpSpec_CF, (columns sc hs col hc).1]

private theorem b134_count {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 9)
    (mem : HeapMem E m H) (cls : word v 14 = BitVec.ofNat 64 sc) :
    ∃ u, (blk 134 Fn.alloc_slot.b134 v m s).blockStep image =
        .next (if 4 * cell sc 0 ≤ (word v 1).toNat then blk 41 Fn.alloc_slot.b41 u m s else blk 135 Fn.alloc_slot.b135 u m s) ∧
      word u 0 = row sc ∧ word u 3 = BitVec.ofNat 64 (cell sc 0) ∧
      ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 16 → u[i] = v[i] := by
  obtain ⟨rd, val⟩ := small_load mem sc 0 hs (by decide)
  have zeroOff : row sc + BitVec.ofNat 64 0 = row sc := BitVec.add_zero _
  rw [zeroOff] at rd val
  change Value.get 64 v[14] = _ at cls
  have cmp := compareCell sc 0 hs (by decide) (word v 1)
  unfold threshold word at cmp
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b134_eval]
  simp only [small_rip, cls, row_addr sc hs, rd, val, cmp, ↓reduceIte]
  split <;> rename_i branch
  all_goals
    simp only [word, branch, ↓reduceIte]
    refine ⟨?_, ?step, ?base, ?count, ?kept⟩
    case step => alloc_slot_jump
    case base => rfl
    case count => exact (columns sc hs 0 (by decide)).2
    case kept => alloc_slot_regs

private theorem b135_count {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 9)
    (mem : HeapMem E m H) (base : word v 0 = row sc) :
    ∃ u, (blk 135 Fn.alloc_slot.b135 v m s).blockStep image =
        .next (if 4 * cell sc 1 ≤ (word v 1).toNat then blk 41 Fn.alloc_slot.b41 u m s else blk 136 Fn.alloc_slot.b136 u m s) ∧
      word u 3 = BitVec.ofNat 64 (cell sc 1) ∧
      ∀ i (hi : i < Reg.count), i ≠ 2 → i ≠ 3 → i ≠ 16 → u[i] = v[i] := by
  obtain ⟨rd, val⟩ := small_load mem sc 1 hs (by decide)
  change Readable m (row sc + 1) 1 at rd
  change memLoad m (row sc + 1) 8 = _ at val
  change Value.get 64 v[0] = _ at base
  have cmp := compareCell sc 1 hs (by decide) (word v 1)
  unfold threshold word at cmp
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b135_eval]
  simp only [base, rd, val, cmp, ↓reduceIte]
  split <;> rename_i branch
  all_goals
    simp only [word, branch, ↓reduceIte]
    refine ⟨?_, ?step, ?count, ?kept⟩
    case step => alloc_slot_jump
    case count => exact (columns sc hs 1 (by decide)).2
    case kept => alloc_slot_regs

private theorem b136_count {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 9)
    (mem : HeapMem E m H) (base : word v 0 = row sc) :
    ∃ u, (blk 136 Fn.alloc_slot.b136 v m s).blockStep image = .next (blk 41 Fn.alloc_slot.b41 u m s) ∧
      word u 3 = BitVec.ofNat 64 (cell sc 2) ∧ ∀ i (hi : i < Reg.count), i ≠ 3 → u[i] = v[i] := by
  obtain ⟨rd, val⟩ := small_load mem sc 2 hs (by decide)
  change Readable m (row sc + 2) 1 at rd
  change memLoad m (row sc + 2) 8 = _ at val
  change Value.get 64 v[0] = _ at base
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b136_eval]
  simp only [base, rd, val, ↓reduceIte]
  refine ⟨?_, ?step, ?count, ?kept⟩
  case step => alloc_slot_jump
  case count => exact (columns sc hs 2 (by decide)).2
  case kept => alloc_slot_regs

private theorem lookupColumn (f : Nat → Nat) (p q : Prop) [Decidable p] [Decidable q] :
    f (if p then 0 else if q then 1 else 2) = (if p then f 0 else if q then f 1 else f 2) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceIte]

/-- The lifted table selection implements `groupCount` for classes 0–8 for every
64-bit usage value. RBX carries the chosen count into block 41. -/
theorem small_count_path {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 9)
    (mem : HeapMem E m H) (cls : word v 14 = BitVec.ofNat 64 sc) :
    ∃ u, StepsLe image 20 (blk 134 Fn.alloc_slot.b134 v m s) (blk 41 Fn.alloc_slot.b41 u m s) ∧
      word u 3 = BitVec.ofNat 64 (groupCount sc (word v 1).toNat) ∧
      ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 16 → u[i] = v[i] := by
  have model : groupCount sc (word v 1).toNat =
      (if 4 * cell sc 0 ≤ (word v 1).toNat then cell sc 0
       else if 4 * cell sc 1 ≤ (word v 1).toNat then cell sc 1 else cell sc 2) := by
    rw [groupCount, ite_eq_left hs]
    exact lookupColumn (fun i => smallCnt.getD (3 * sc + i) 0)
      (4 * cell sc 0 ≤ (word v 1).toNat) (4 * cell sc 1 ≤ (word v 1).toNat)
  rw [model]
  obtain ⟨u, s0, row0, count0, k0⟩ := b134_count v s sc hs mem cls
  by_cases first : 4 * cell sc 0 ≤ (word v 1).toNat
  · rw [ite_eq_left first] at s0 ⊢
    exact ⟨u, StepsLe.blockAt func_alloc_slot s0 (by decide), count0, k0⟩
  rw [ite_eq_right first] at s0 ⊢
  have p0 := StepsLe.blockAt (n := 8) func_alloc_slot s0 (by decide)
  obtain ⟨w, s1, count1, k1⟩ := b135_count u s sc hs mem row0
  have usage : word u 1 = word v 1 :=
    congrArg (Value.get 64) (k0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [usage] at s1
  by_cases second : 4 * cell sc 1 ≤ (word v 1).toNat
  · rw [ite_eq_left second] at s1 ⊢
    refine ⟨w, p0.trans (StepsLe.blockAt (n := 12) func_alloc_slot s1 (by decide)), count1,
      fun i hi n0 n2 n3 n16 => (k1 i hi n2 n3 n16).trans (k0 i hi n0 n2 n3 n16)⟩
  rw [ite_eq_right second] at s1 ⊢
  have row1 : word w 0 = row sc :=
    (congrArg (Value.get 64) (k1 0 (by decide) (by decide) (by decide) (by decide))).trans row0
  obtain ⟨z, s2, count2, k2⟩ := b136_count w s sc hs mem row1
  exact ⟨z, (p0.trans (StepsLe.blockAt (n := 8) func_alloc_slot s1 (by decide))).trans
    (StepsLe.blockAt (n := 4) func_alloc_slot s2 (by decide)), count2,
    fun i hi n0 n2 n3 n16 => (k2 i hi n3).trans ((k1 i hi n2 n3 n16).trans (k0 i hi n0 n2 n3 n16))⟩

end ProvableZdr.Mallocng.AllocSlot
