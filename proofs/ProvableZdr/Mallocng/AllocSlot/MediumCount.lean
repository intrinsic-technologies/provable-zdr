import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.AllocSlot.GroupSize
import ProvableZdr.Llama2c.Img.Evals178
import X86Proofs.Refine.Lemma.Norm

/-! The two halving loops in the inlined medium class group-count selection. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

/-- Registers outside the count computation's scratch and flags. -/
def CountKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 16 → i ≠ 19 → w[i] = v[i]

private theorem CountKeeps.trans {v w z} (vw : CountKeeps v w) (wz : CountKeeps w z) : CountKeeps v z :=
  fun i hi n0 n2 n3 n16 n19 => (wz i hi n0 n2 n3 n16 n19).trans (vw i hi n0 n2 n3 n16 n19)

private theorem CountKeeps.usage {v w} (k : CountKeeps v w) : word w 1 = word v 1 :=
  congrArg (Value.get 64) (k 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem CountKeeps.stride {v w} (k : CountKeeps v w) : word w 13 = word v 13 :=
  congrArg (Value.get 64) (k 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem medium_rip : place_alloc_slot.pc Fn.alloc_slot.code 160 + 7 +
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 3) = medCntAddr := by decide +kernel

private theorem medium_load {E H m} (mem : HeapMem E m H) (i : Nat) (hi : i < 4) :
    Readable m (medCntAddr + BitVec.ofNat 64 i) 1 ∧
      memLoad m (medCntAddr + BitVec.ofNat 64 i) 8 = BitVec.ofNat 8 (medCnt.getD i 0) := by
  have member : (⟨medCntAddr + BitVec.ofNat 64 i, 1, BitVec.ofNat 64 (medCnt.getD i 0)⟩ : Field) ∈ H.fields := by
    have byte : (⟨medCntAddr + BitVec.ofNat 64 i, 1, BitVec.ofNat 64 (medCnt.getD i 0)⟩ : Field) ∈
        (List.range 4).map (fun j => ⟨medCntAddr + BitVec.ofNat 64 j, 1, BitVec.ofNat 64 (medCnt.getD j 0)⟩) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    simp only [HeapState.fields, rodataFields, List.mem_append, byte, or_true, true_or]
  obtain ⟨r, val⟩ := mem.fields _ member
  exact ⟨r, val.trans (by simp)⟩

private theorem maskIndex : ∀ sc, sc < 48 →
    (((BitVec.ofNat 64 sc).setWidth 32 &&& 3).setWidth 64) = BitVec.ofNat 64 (sc % 4) := by decide +kernel

private theorem mediumCell : ∀ i, i < 4 →
    (BitVec.ofNat 8 (medCnt.getD i 0)).setWidth 64 = BitVec.ofNat 64 (medCnt.getD i 0) ∧
    0 < medCnt.getD i 0 ∧ medCnt.getD i 0 ≤ 32 := by decide +kernel

private theorem b34_count {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 48)
    (mem : HeapMem E m H) (cls : word v 12 = BitVec.ofNat 64 sc) :
    ∃ w, (blk 34 Fn.alloc_slot.b34 v m s).blockStep image = .next (blk 36 Fn.alloc_slot.b36 w m s) ∧
      word w 3 = BitVec.ofNat 64 (medCnt.getD (sc % 4) 0) ∧ CountKeeps v w := by
  have hi : sc % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨rd, val⟩ := medium_load mem (sc % 4) hi
  change Value.get 64 v[12] = _ at cls
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b34_eval]
  simp only [cls, medium_rip, maskIndex sc hs, rd, val, ↓reduceIte]
  refine ⟨?_, ?step, ?count, ?kept⟩
  case step => alloc_slot_jump
  case count => exact (mediumCell (sc % 4) hi).1
  case kept => alloc_slot_regs

private theorem halfWord : ∀ n, n ≤ 32 →
    (((BitVec.ofNat 64 n).setWidth 32).sshiftRight 1).setWidth 64 = BitVec.ofNat 64 (n / 2) := by decide +kernel

private theorem oddWord : ∀ n, n ≤ 32 →
    (!(testFlags ((BitVec.ofNat 64 n).setWidth 8 &&& 1)).ZF.getD false) = decide (n % 2 ≠ 0) := by decide +kernel

private theorem fourWord : ∀ n, n ≤ 32 →
    (cbwSpec 64 (((BitVec.ofNat 64 n) <<< 2).setWidth 32)).toNat = 4 * n := by decide +kernel

private theorem b36_count (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat)
    (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n) :
    ∃ w, (blk 36 Fn.alloc_slot.b36 v m s).blockStep image = .next
        (if n % 2 ≠ 0 then blk 40 Fn.alloc_slot.b40 w m s else blk 37 Fn.alloc_slot.b37 w m s) ∧
      word w 3 = BitVec.ofNat 64 n ∧ CountKeeps v w := by
  change Value.get 64 v[3] = _ at count
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b36_eval]
  simp only [count, oddWord n hi, decide_eq_true_eq]
  split <;> rename_i branch
  all_goals
    try simp only [branch, ↓reduceIte]
    refine ⟨?_, ?step, ?word, ?kept⟩
    case step => alloc_slot_jump
    case word => exact count
    case kept => alloc_slot_regs

private theorem b37_count (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat)
    (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n) :
    ∃ w, (blk 37 Fn.alloc_slot.b37 v m s).blockStep image = .next
        (if (word v 1).toNat < 4 * n then blk 35 Fn.alloc_slot.b35 w m s else blk 38 Fn.alloc_slot.b38 w m s) ∧
      word w 3 = BitVec.ofNat 64 n ∧ CountKeeps v w := by
  change Value.get 64 v[3] = _ at count
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b37_eval]
  simp only [count, Refine.cmpSpec_CF, decide_eq_true_eq, fourWord n hi, word]
  split <;> rename_i branch
  all_goals
    try simp only [branch, ↓reduceIte]
    refine ⟨?_, ?step, ?word, ?kept⟩
    case step => alloc_slot_jump
    case word => exact count
    case kept => alloc_slot_regs

private theorem b38_count (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 38 Fn.alloc_slot.b38 v m s).blockStep image = .next (blk 40 Fn.alloc_slot.b40 w m s) ∧
      word w 3 = word v 3 ∧ CountKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b38_eval]
  refine ⟨?_, ?step, ?word, ?kept⟩
  case step => alloc_slot_jump
  case word => rfl
  case kept => alloc_slot_regs

private theorem b35_count (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat)
    (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n) :
    ∃ w, (blk 35 Fn.alloc_slot.b35 v m s).blockStep image = .next (blk 36 Fn.alloc_slot.b36 w m s) ∧
      word w 3 = BitVec.ofNat 64 (n / 2) ∧ CountKeeps v w := by
  change Value.get 64 v[3] = _ at count
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b35_eval]
  simp only [count]
  refine ⟨?_, ?step, ?word, ?kept⟩
  case step => alloc_slot_jump
  case word => exact halfWord n hi
  case kept => alloc_slot_regs

private theorem b39_count (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat)
    (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n) :
    ∃ w, (blk 39 Fn.alloc_slot.b39 v m s).blockStep image = .next (blk 40 Fn.alloc_slot.b40 w m s) ∧
      word w 3 = BitVec.ofNat 64 (n / 2) ∧ CountKeeps v w := by
  change Value.get 64 v[3] = _ at count
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b39_eval]
  simp only [count]
  refine ⟨?_, ?step, ?word, ?kept⟩
  case step => alloc_slot_jump
  case word => exact halfWord n hi
  case kept => alloc_slot_regs

private theorem productTest : ∀ sc, sc < 48 → ∀ n, n ≤ 32 →
    let prod := ((BitVec.ofNat 64 n).setWidth 32).signExtend 64 * BitVec.ofNat 64 (16 * sizeClass sc)
    (!((cmpSpec prod 1048575).CF || (cmpSpec prod 1048575).ZF)) = decide (65536 ≤ sizeClass sc * n) := by
  decide +kernel

private theorem b40_count (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc n : Nat)
    (hs : sc < 48) (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) :
    ∃ w, (blk 40 Fn.alloc_slot.b40 v m s).blockStep image = .next
        (if 65536 ≤ sizeClass sc * n then blk 39 Fn.alloc_slot.b39 w m s else blk 41 Fn.alloc_slot.b41 w m s) ∧
      word w 3 = BitVec.ofNat 64 n ∧ CountKeeps v w := by
  change Value.get 64 v[3] = _ at count
  change Value.get 64 v[13] = _ at stride
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b40_eval]
  simp only [count, stride, productTest sc hs n hi, decide_eq_true_eq]
  split <;> rename_i branch
  all_goals
    try simp only [branch, ↓reduceIte]
    refine ⟨?_, ?step, ?result, ?kept⟩
    case step => alloc_slot_jump
    case result => exact count
    case kept => alloc_slot_regs

private def byUsage (usage n : Nat) := n % 2 == 0 && decide (usage < 4 * n)
private def byOffset (sc n : Nat) := decide (65536 ≤ sizeClass sc * n)

private theorem usage_loop (m : KernelData) (s : List (Frame KernelData)) (usage n : Nat) (v : Regs)
    (pos : 0 < n) (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n) (used : (word v 1).toNat = usage) :
    ∃ w, StepsLe image (12 * (n + 1)) (blk 36 Fn.alloc_slot.b36 v m s) (blk 40 Fn.alloc_slot.b40 w m s) ∧
      word w 3 = BitVec.ofNat 64 (halveWhile (byUsage usage) n) ∧ CountKeeps v w := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    obtain ⟨a, cond, ca, ka⟩ := b36_count v m s n hi count
    by_cases odd : n % 2 ≠ 0
    · rw [ite_eq_left odd] at cond
      rw [halveWhile, ite_eq_right (show ¬ (1 < n ∧ byUsage usage n) by simp [byUsage, odd])]
      exact ⟨a, (StepsLe.blockAt (n := 4) func_alloc_slot cond (by decide)).mono (by omega), ca, ka⟩
    obtain ⟨b, test, cb, kb⟩ := b37_count a m s n hi ca
    rw [ite_eq_right odd] at cond
    rw [ka.usage, used] at test
    have ab := StepsLe.blockAt (n := 4) func_alloc_slot cond (by decide)
    by_cases sparse : usage < 4 * n
    · rw [ite_eq_left sparse] at test
      obtain ⟨c, shift, cc, kc⟩ := b35_count b m s n hi cb
      obtain ⟨w, tail, finish, kw⟩ := ih (n / 2) (by omega) c (by omega) (by omega) cc
        (by rw [kc.usage, kb.usage, ka.usage, used])
      have next : 1 < n ∧ byUsage usage n := ⟨by omega, by simp [byUsage, (show n % 2 = 0 by omega), sparse]⟩
      rw [halveWhile, ite_eq_left next]
      exact ⟨w, (((ab.trans (StepsLe.blockAt (n := 4) func_alloc_slot test (by decide))).trans
        (StepsLe.blockAt (n := 4) func_alloc_slot shift (by decide))).trans tail).mono (by omega),
        finish, ((ka.trans kb).trans kc).trans kw⟩
    · rw [ite_eq_right sparse] at test
      obtain ⟨w, leave, cw, kw⟩ := b38_count b m s
      rw [halveWhile, ite_eq_right (show ¬ (1 < n ∧ byUsage usage n) by simp [byUsage, sparse])]
      exact ⟨w, ((ab.trans (StepsLe.blockAt (n := 4) func_alloc_slot test (by decide))).trans
        (StepsLe.blockAt (n := 4) func_alloc_slot leave (by decide))).mono (by omega),
        cw.trans cb, (ka.trans kb).trans kw⟩

private theorem offset_loop (m : KernelData) (s : List (Frame KernelData)) (sc n : Nat) (v : Regs)
    (hs : sc < 48) (pos : 0 < n) (hi : n ≤ 32) (count : word v 3 = BitVec.ofNat 64 n)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) :
    ∃ w, StepsLe image (8 * (n + 1)) (blk 40 Fn.alloc_slot.b40 v m s) (blk 41 Fn.alloc_slot.b41 w m s) ∧
      word w 3 = BitVec.ofNat 64 (halveWhile (byOffset sc) n) ∧ CountKeeps v w := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    obtain ⟨a, test, ca, ka⟩ := b40_count v m s sc n hs hi count stride
    by_cases large : 65536 ≤ sizeClass sc * n
    · have above : 1 < n := by
        by_cases more : 1 < n
        · exact more
        have eq : n = 1 := by omega
        have mx : ∀ i, i < 48 → sizeClass i ≤ 8191 := by decide
        have := mx sc hs
        simp [eq] at large
        omega
      rw [ite_eq_left large] at test
      obtain ⟨b, shift, cb, kb⟩ := b39_count a m s n hi ca
      obtain ⟨w, tail, cw, kw⟩ := ih (n / 2) (by omega) b (by omega) (by omega) cb
        (kb.stride.trans (ka.stride.trans stride))
      rw [halveWhile, ite_eq_left (show 1 < n ∧ byOffset sc n from ⟨above, by simp [byOffset, large]⟩)]
      exact ⟨w, (((StepsLe.blockAt (n := 4) func_alloc_slot test (by decide)).trans
        (StepsLe.blockAt (n := 4) func_alloc_slot shift (by decide))).trans tail).mono (by omega),
        cw, (ka.trans kb).trans kw⟩
    · rw [ite_eq_right large] at test
      rw [halveWhile, ite_eq_right (show ¬ (1 < n ∧ byOffset sc n) by simp [byOffset, large])]
      exact ⟨a, (StepsLe.blockAt (n := 4) func_alloc_slot test (by decide)).mono (by omega), ca, ka⟩

private theorem halve_bounds (test : Nat → Bool) (n : Nat) (pos : 0 < n) :
    0 < halveWhile test n ∧ halveWhile test n ≤ n := by
  rw [halveWhile]
  split
  · rename_i cond
    obtain ⟨hp, hu⟩ := halve_bounds test (n / 2) (by omega)
    exact ⟨hp, by omega⟩
  · exact ⟨pos, Nat.le_refl _⟩
termination_by n

/-- Blocks 34–40 select the frozen table count, then run both halving loops. On return
to block 41, RBX contains the count before the singleton check in `groupCount`. -/
theorem medium_count_path {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 48)
    (mem : HeapMem E m H) (cls : word v 12 = BitVec.ofNat 64 sc)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) :
    let start := medCnt.getD (sc % 4) 0
    let reduced := halveWhile (fun c => c % 2 == 0 && decide ((word v 1).toNat < 4 * c)) start
    let count := halveWhile (fun c => decide (65536 ≤ sizeClass sc * c)) reduced
    ∃ w, StepsLe image 672 (blk 34 Fn.alloc_slot.b34 v m s) (blk 41 Fn.alloc_slot.b41 w m s) ∧
      word w 3 = BitVec.ofNat 64 count ∧ CountKeeps v w := by
  obtain ⟨a, init, ca, ka⟩ := b34_count v s sc hs mem cls
  obtain ⟨_, pos, hi⟩ := mediumCell (sc % 4) (Nat.mod_lt _ (by decide))
  obtain ⟨b, usagePath, cb, kb⟩ := usage_loop m s (word v 1).toNat _ a pos hi ca (congrArg BitVec.toNat ka.usage)
  obtain ⟨p, h⟩ := halve_bounds (byUsage (word v 1).toNat) _ pos
  obtain ⟨w, offsetPath, cw, kw⟩ := offset_loop m s sc _ b hs p (Nat.le_trans h hi) cb (kb.stride.trans (ka.stride.trans stride))
  exact ⟨w, (((StepsLe.blockAt (n := 8) func_alloc_slot init (by decide)).trans usagePath).trans offsetPath).mono
    (by omega), cw, (ka.trans kb).trans kw⟩

end ProvableZdr.Mallocng.AllocSlot
