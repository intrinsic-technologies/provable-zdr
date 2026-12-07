import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.AllocSlot.GroupSize
import ProvableZdr.Llama2c.Img.Evals178
import ProvableZdr.Llama2c.Img.Evals179

/-! The singleton promotion and the half-page comparison for nested and mapped groups. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

/-- Registers preserved from the count test to the nested-group class lookup. -/
def NestedKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 9 → i ≠ 16 → i ≠ 19 → w[i] = v[i]

theorem NestedKeeps.trans {v w z} (vw : NestedKeeps v w) (wz : NestedKeeps w z) : NestedKeeps v z :=
  fun i hi n0 n2 n3 n9 n16 n19 => (wz i hi n0 n2 n3 n9 n16 n19).trans (vw i hi n0 n2 n3 n9 n16 n19)

theorem NestedKeeps.reg {v w} (k : NestedKeeps v w) (i : Nat) (hi : i < Reg.count) (n0 : i ≠ 0)
    (n2 : i ≠ 2) (n3 : i ≠ 3) (n9 : i ≠ 9) (n16 : i ≠ 16) (n19 : i ≠ 19) : word w i hi = word v i hi :=
  congrArg (Value.get 64) (k i hi n0 n2 n3 n9 n16 n19)

private theorem singletonTest : ∀ n, n ≤ 32 →
    (cmpSpec ((BitVec.ofNat 64 n).setWidth 32) 1).ZF = decide (n = 1) ∧
      ((BitVec.ofNat 64 n).setWidth 32).signExtend 64 = BitVec.ofNat 64 n := by decide +kernel

theorem b41_count (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat)
    (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n) :
    ∃ w, (blk 41 Fn.alloc_slot.b41 v m s).blockStep image = .next
      (if n = 1 then blk 47 Fn.alloc_slot.b47 w m s else blk 42 Fn.alloc_slot.b42 w m s) ∧
      word w 2 = BitVec.ofNat 64 n ∧ word w 3 = BitVec.ofNat 64 n ∧ NestedKeeps v w := by
  change Value.get 64 v[3] = _ at count
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b41_eval]
  simp only [count, (singletonTest n hi).1, (singletonTest n hi).2, decide_eq_true_eq]
  split <;> rename_i cond
  all_goals
    first | subst n | skip
    try simp only [cond]
    refine ⟨?_, ?step, ?rdx, ?rbx, ?kept⟩
    case step => alloc_slot_jump
    case rdx => rfl
    case rbx => exact count
    case kept => alloc_slot_regs

private theorem singletonPageTest : ∀ sc, sc < 48 → 16 * sizeClass sc + 16 ≤ 2048 →
    let f := cmpSpec (BitVec.ofNat 64 (16 * sizeClass sc) + 16) 2048
    (!(f.CF || f.ZF)) = false := by decide +kernel

theorem b47_promote (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (hs : sc < 48) (small : 16 * sizeClass sc + 16 ≤ 2048)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) :
    ∃ w, (blk 47 Fn.alloc_slot.b47 v m s).blockStep image = .next (blk 48 Fn.alloc_slot.b48 w m s) ∧
      NestedKeeps v w := by
  change Value.get 64 v[13] = _ at stride
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b47_eval]
  simp only [stride, singletonPageTest sc hs small, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?kept⟩
  case step => alloc_slot_jump
  case kept => alloc_slot_regs

theorem b48_two (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 48 Fn.alloc_slot.b48 v m s).blockStep image = .next (blk 42 Fn.alloc_slot.b42 w m s) ∧
      word w 2 = 2 ∧ word w 3 = 2 ∧ NestedKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b48_eval]
  refine ⟨?_, ?step, ?rdx, ?rbx, ?kept⟩
  case step => alloc_slot_jump
  case rdx => rfl
  case rbx => rfl
  case kept => alloc_slot_regs

private theorem nestedPageTest : ∀ sc, sc < 48 → ∀ n, n ≤ 32 → 16 * (sizeClass sc * n) + 16 ≤ 2048 →
    let bytes := BitVec.ofNat 64 (16 * sizeClass sc) * BitVec.ofNat 64 n
    let f := cmpSpec (bytes + 16) 2048
    (f.CF || f.ZF) = true ∧ bytes = BitVec.ofNat 64 (16 * (sizeClass sc * n)) := by decide +kernel

theorem b42_nested_counts (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc n : Nat) (hs : sc < 48)
    (hi : n ≤ 32) (nested : 16 * (sizeClass sc * n) + 16 ≤ 2048)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) (rdx : word v 2 = BitVec.ofNat 64 n) :
    ∃ w, (blk 42 Fn.alloc_slot.b42 v m s).blockStep image = .next (blk 98 Fn.alloc_slot.b98 w m s) ∧
      word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * n)) ∧ word w 3 = word v 3 ∧ word w 2 = word v 2 ∧ NestedKeeps v w := by
  change Value.get 64 v[13] = _ at stride
  change Value.get 64 v[2] = _ at rdx
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b42_eval]
  simp only [stride, rdx, (nestedPageTest sc hs n hi nested).1, ↓reduceIte]
  refine ⟨?_, ?step, ?bytes, ?rbx, ?rdx, ?kept⟩
  case step => alloc_slot_jump
  case bytes => exact (nestedPageTest sc hs n hi nested).2
  case rbx => rfl
  case rdx => rfl
  case kept => alloc_slot_regs

theorem b42_nested (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc n : Nat) (hs : sc < 48)
    (hi : n ≤ 32) (nested : 16 * (sizeClass sc * n) + 16 ≤ 2048)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) (rdx : word v 2 = BitVec.ofNat 64 n) :
    ∃ w, (blk 42 Fn.alloc_slot.b42 v m s).blockStep image = .next (blk 98 Fn.alloc_slot.b98 w m s) ∧
      word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * n)) ∧ word w 3 = word v 3 ∧ NestedKeeps v w := by
  obtain ⟨w,step,size,rbx,_,keep⟩ := b42_nested_counts v m s sc n hs hi nested stride rdx
  exact ⟨w,step,size,rbx,keep⟩

/-- The mapped branch also sets R8 to four times the chosen count. -/
def MappingKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 8 → i ≠ 9 → i ≠ 16 → i ≠ 19 → w[i] = v[i]

private theorem NestedKeeps.mappingTrans {v w z} (vw : NestedKeeps v w) (wz : MappingKeeps w z) : MappingKeeps v z :=
  fun i h n0 n2 n3 n8 n9 n16 n19 => (wz i h n0 n2 n3 n8 n9 n16 n19).trans (vw i h n0 n2 n3 n9 n16 n19)

private theorem mappedPageTest : ∀ sc, sc < 48 → ∀ n, n ≤ 32 → 2048 < 16 * (sizeClass sc * n) + 16 →
    let bytes := BitVec.ofNat 64 (16 * sizeClass sc) * BitVec.ofNat 64 n
    let f := cmpSpec (bytes + 16) 2048
    (f.CF || f.ZF) = false ∧ bytes = BitVec.ofNat 64 (16 * (sizeClass sc * n)) := by decide +kernel

private theorem b42_mapped (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc n : Nat) (hs : sc < 48)
    (hi : n ≤ 32) (mapped : 2048 < 16 * (sizeClass sc * n) + 16)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) (rdx : word v 2 = BitVec.ofNat 64 n) :
    ∃ w, (blk 42 Fn.alloc_slot.b42 v m s).blockStep image = .next (blk 43 Fn.alloc_slot.b43 w m s) ∧
      word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * n)) ∧ word w 3 = word v 3 ∧ NestedKeeps v w := by
  change Value.get 64 v[13] = _ at stride
  change Value.get 64 v[2] = _ at rdx
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b42_eval]
  simp only [stride, rdx, (mappedPageTest sc hs n hi mapped).1, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?bytes, ?rbx, ?kept⟩
  case step => alloc_slot_jump
  case bytes => exact (mappedPageTest sc hs n hi mapped).2
  case rbx => rfl
  case kept => alloc_slot_regs

private theorem fourCount : ∀ n, n ≤ 32 →
    (((BitVec.ofNat 64 n <<< 2).setWidth 32).signExtend 64) = BitVec.ofNat 64 (4 * n) := by decide +kernel

private theorem b43_mapped (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat) (hi : n ≤ 32)
    (count : word v 3 = BitVec.ofNat 64 n) :
    ∃ w, (blk 43 Fn.alloc_slot.b43 v m s).blockStep image = .next (blk 44 Fn.alloc_slot.b44 w m s) ∧
      word w 8 = BitVec.ofNat 64 (4 * n) ∧ word w 9 = word v 9 ∧ word w 3 = word v 3 ∧ MappingKeeps v w := by
  change Value.get 64 v[3] = _ at count
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b43_eval]
  simp only [count, fourCount n hi]
  refine ⟨?_, ?step, ?times, ?bytes, ?rbx, ?kept⟩
  case step => alloc_slot_jump
  case times => rfl
  case bytes => rfl
  case rbx => rfl
  case kept => alloc_slot_regs

private theorem singleMapped : ∀ sc, sc < 48 → 2048 < 16 * sizeClass sc + 16 →
    let f := cmpSpec (BitVec.ofNat 64 (16 * sizeClass sc) + 16) 2048
    (!(f.CF || f.ZF)) = true := by decide +kernel

private theorem b47_mapped (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (hs : sc < 48) (large : 2048 < 16 * sizeClass sc + 16)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) :
    ∃ w, (blk 47 Fn.alloc_slot.b47 v m s).blockStep image = .next (blk 49 Fn.alloc_slot.b49 w m s) ∧
      word w 3 = word v 3 ∧ NestedKeeps v w := by
  change Value.get 64 v[13] = _ at stride
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b47_eval]
  simp only [stride, singleMapped sc hs large, ↓reduceIte]
  refine ⟨?_, ?step, ?rbx, ?kept⟩
  case step => alloc_slot_jump
  case rbx => rfl
  case kept => alloc_slot_regs

private theorem b49_mapped (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 49 Fn.alloc_slot.b49 v m s).blockStep image = .next (blk 44 Fn.alloc_slot.b44 w m s) ∧
      word w 8 = 4 ∧ word w 9 = word v 13 ∧ word w 3 = word v 3 ∧ MappingKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b49_eval]
  refine ⟨?_, ?step, ?times, ?bytes, ?rbx, ?kept⟩
  case step => alloc_slot_jump
  case times => rfl
  case bytes => rfl
  case rbx => rfl
  case kept => alloc_slot_regs

/-- The mapped branch reaches the bounce accounting at block 44. It has computed
the product and comparison count for either a singleton or a larger group. -/
theorem mapped_size_path (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc raw : Nat) (hs : sc < 48)
    (hi : raw ≤ 32) (count : word v 3 = BitVec.ofNat 64 raw) (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (n : Nat) (chosen : n = if raw = 1 ∧ 16 * sizeClass sc + 16 ≤ 2048 then 2 else raw)
    (mapped : 2048 < 16 * (sizeClass sc * n) + 16) :
    ∃ w, StepsLe image 40 (blk 41 Fn.alloc_slot.b41 v m s) (blk 44 Fn.alloc_slot.b44 w m s) ∧
      word w 3 = BitVec.ofNat 64 n ∧ word w 8 = BitVec.ofNat 64 (4 * n) ∧
      word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * n)) ∧ MappingKeeps v w := by
  obtain ⟨a, test, da, ba, ka⟩ := b41_count v m s raw hi count
  have sa := (ka.reg 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride
  have n32 : n ≤ 32 := by rw [chosen]; split <;> omega
  have through (b : Regs) (path : StepsLe image 24 (blk 41 Fn.alloc_slot.b41 v m s) (blk 42 Fn.alloc_slot.b42 b m s))
      (d : word b 2 = BitVec.ofNat 64 n) (c : word b 3 = BitVec.ofNat 64 n) (k : NestedKeeps v b) :
      ∃ w, StepsLe image 40 (blk 41 Fn.alloc_slot.b41 v m s) (blk 44 Fn.alloc_slot.b44 w m s) ∧
        word w 3 = BitVec.ofNat 64 n ∧ word w 8 = BitVec.ofNat 64 (4 * n) ∧
        word w 9 = BitVec.ofNat 64 (16 * (sizeClass sc * n)) ∧ MappingKeeps v w := by
    have sb := (k.reg 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride
    obtain ⟨x, cmp, sz, bx, kx⟩ := b42_mapped b m s sc n hs n32 mapped sb d
    obtain ⟨w, step, times, bytes, bw, kw⟩ := b43_mapped x m s n n32 (bx.trans c)
    exact ⟨w, (path.trans (StepsLe.blockAt (n := 8) func_alloc_slot cmp (by decide))).trans
      (StepsLe.blockAt (n := 8) func_alloc_slot step (by decide)), bw.trans (bx.trans c),
      times, bytes.trans sz, (k.trans kx).mappingTrans kw⟩
  by_cases single : raw = 1
  · rw [ite_eq_left single] at test
    by_cases small : 16 * sizeClass sc + 16 ≤ 2048
    · have two : n = 2 := chosen.trans (ite_eq_left ⟨single, small⟩)
      obtain ⟨b, sel, kb⟩ := b47_promote a m s sc hs small sa
      obtain ⟨z, move, dz, bz, kz⟩ := b48_two b m s
      apply through z (((StepsLe.blockAt (n := 8) func_alloc_slot test (by decide)).trans
        (StepsLe.blockAt (n := 8) func_alloc_slot sel (by decide))).trans
        (StepsLe.blockAt (n := 8) func_alloc_slot move (by decide))) (by rw [two]; exact dz) (by rw [two]; exact bz) ((ka.trans kb).trans kz)
    · have one : n = 1 := (chosen.trans (ite_eq_right (by simp [small]))).trans single
      obtain ⟨b, cmp, cb, kb⟩ := b47_mapped a m s sc hs (by omega) sa
      obtain ⟨w, leave, times, bytes, cw, kw⟩ := b49_mapped b m s
      have sb := (kb.reg 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sa
      rw [one, Nat.mul_one, Nat.mul_one]
      exact ⟨w, (((StepsLe.blockAt (n := 8) func_alloc_slot test (by decide)).trans
        (StepsLe.blockAt (n := 8) func_alloc_slot cmp (by decide))).trans
        (StepsLe.blockAt (n := 8) func_alloc_slot leave (by decide))).mono (by decide),
        cw.trans (cb.trans (single ▸ ba)), times, bytes.trans sb, (ka.trans kb).mappingTrans kw⟩
  · have same : n = raw := chosen.trans (ite_eq_right (by simp [single]))
    rw [ite_eq_right single] at test
    exact through a (StepsLe.blockAt func_alloc_slot test (by decide)) (same ▸ da) (same ▸ ba) ka

end ProvableZdr.Mallocng.AllocSlot
