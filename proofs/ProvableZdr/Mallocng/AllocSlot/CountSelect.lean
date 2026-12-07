import ProvableZdr.Mallocng.AllocSlot.CountEntry
import ProvableZdr.Mallocng.AllocSlot.SmallCount
import ProvableZdr.Mallocng.AllocSlot.MediumCount

/-! The saved request, runtime usage and frozen count tables at the group-creation cut. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

/-- Count at block 41, before the possible promotion of a singleton. -/
def tableCount (sc usage : Nat) : Nat :=
  if sc < 9 then groupCount sc usage else
    let byUsage := halveWhile (fun c => c % 2 == 0 && decide (usage < 4 * c)) (medCnt.getD (sc % 4) 0)
    halveWhile (fun c => decide (65536 ≤ sizeClass sc * c)) byUsage

def promote (sc n : Nat) := if n = 1 ∧ 16 * sizeClass sc + 16 ≤ 2048 then 2 else n

theorem promote_tableCount (sc usage : Nat) : promote sc (tableCount sc usage) = groupCount sc usage := by
  by_cases small : sc < 9
  · have rows : ∀ i, i < 9 → ∀ j, j < 3 → 1 < smallCnt.getD (3*i + j) 0 := by decide +kernel
    have many : 1 < groupCount sc usage := by
      rw [groupCount, ite_eq_left small]
      apply rows sc small
      repeat' split
      all_goals decide
    simp only [tableCount, ite_eq_left small, promote, show groupCount sc usage ≠ 1 by omega,
      false_and, ite_false]
  · rw [tableCount, ite_eq_right small, groupCount, ite_eq_right small]
    rfl

theorem tableCount_bounds (sc usage : Nat) (hs : sc < 48) :
    0 < tableCount sc usage ∧ tableCount sc usage ≤ 32 := by
  have ⟨pos, hi, _⟩ := groupCount_facts sc usage hs
  have eq := promote_tableCount sc usage
  unfold promote at eq
  split at eq
  · rename_i cond
    rw [cond.1]
    decide
  · rw [eq]
    exact ⟨pos, hi⟩

/-- Registers with a specific role at the end of the two count-selection branches. -/
structure CountState (v w : Regs) (m : KernelData) (sc : Nat) : Prop where
  usage : word w 1 = memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64
  request : word w 7 = memLoad m (word v 4 + 16) 64
  classes : word w 8 = sizeClassesAddr
  count : word w 3 = BitVec.ofNat 64 (tableCount sc (word w 1).toNat)
  kept : ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 7 → i ≠ 8 →
    i ≠ 16 → i ≠ 19 → i ≠ 20 → i ≠ 21 → w[i] = v[i]

/-- From the successful meta branch through both count loops to the singleton test.
The memory is unchanged and the class's usage counter is unrestricted. -/
theorem count_path {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 48)
    (mem : HeapMem E m H) (ctx : word v 15 = ctxAddr) (cls : word v 12 = BitVec.ofNat 64 sc)
    (index : word v 14 = BitVec.ofNat 64 sc) (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (request : Readable m (word v 4 + 16) 8) :
    ∃ w, StepsLe image 680 (blk 133 Fn.alloc_slot.b133 v m s) (blk 41 Fn.alloc_slot.b41 w m s) ∧
      CountState v w m sc := by
  obtain ⟨a, branch, used, arg, tab, ka⟩ := b133_count v s sc hs mem ctx cls index request
  have same (i : Nat) (hi : i < Reg.count) (h1 : i ≠ 1) (h7 : i ≠ 7) (h8 : i ≠ 8)
      (h19 : i ≠ 19) (h20 : i ≠ 20) (h21 : i ≠ 21) : word a i hi = word v i hi :=
    congrArg (Value.get 64) (ka i hi h1 h7 h8 h19 h20 h21)
  have finish (w : Regs) (path : StepsLe image 680 (blk 133 Fn.alloc_slot.b133 v m s) (blk 41 Fn.alloc_slot.b41 w m s))
      (k : CountKeeps a w) (count : word w 3 = BitVec.ofNat 64 (tableCount sc (word a 1).toNat)) :
      ∃ w, StepsLe image 680 (blk 133 Fn.alloc_slot.b133 v m s) (blk 41 Fn.alloc_slot.b41 w m s) ∧ CountState v w m sc := by
    have reg (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h2 : i ≠ 2) (h3 : i ≠ 3)
        (h16 : i ≠ 16) (h19 : i ≠ 19) : word w i hi = word a i hi :=
      congrArg (Value.get 64) (k i hi h0 h2 h3 h16 h19)
    have u := reg 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨w, path, u.trans used, ?_, ?_, by rw [u]; exact count, ?_⟩
    · exact (reg 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg
    · exact (reg 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans tab
    · exact fun i hi n0 n1 n2 n3 n7 n8 n16 n19 n20 n21 =>
        (k i hi n0 n2 n3 n16 n19).trans (ka i hi n1 n7 n8 n19 n20 n21)
  by_cases small : sc < 9
  · rw [ite_eq_right (show ¬9 ≤ sc by omega)] at branch
    obtain ⟨w, path, count, k⟩ := small_count_path a s sc small mem
      ((same 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans index)
    exact finish w (((StepsLe.blockAt (n := 8) func_alloc_slot branch (by decide)).trans path).mono (by decide))
      (fun i hi h0 h2 h3 h16 _ => k i hi h0 h2 h3 h16) (by rwa [tableCount, ite_eq_left small])
  · rw [ite_eq_left (show 9 ≤ sc by omega)] at branch
    obtain ⟨w, path, count, k⟩ := medium_count_path a s sc hs mem
      ((same 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cls)
      ((same 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride)
    exact finish w ((StepsLe.blockAt (n := 8) func_alloc_slot branch (by decide)).trans path) k
      (by rwa [tableCount, ite_eq_right small])

end ProvableZdr.Mallocng.AllocSlot
