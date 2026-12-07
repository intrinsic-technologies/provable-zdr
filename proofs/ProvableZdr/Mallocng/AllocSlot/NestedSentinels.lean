import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Llama2c.Img.Evals192
import ProvableZdr.Llama2c.Img.Evals193

/-! The nested group's permanent check bytes, including the final boundary. -/

namespace ProvableZdr.Mallocng.AllocSlot
set_option maxRecDepth 8192
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe KeptBytes)

private def LoopKept (v w : Regs) : Prop := ∀ j (hj : j < Reg.count),
  j ≠ 0 → j ≠ 1 → j ≠ 20 → j ≠ 21 → w[j] = v[j]

private theorem LoopKept.word {v w : Regs} (h : LoopKept v w) (j : Nat)
    (hj : j < Reg.count := by decide) (j0 : j ≠ 0 := by decide) (j1 : j ≠ 1 := by decide)
    (j20 : j ≠ 20 := by decide) (j21 : j ≠ 21 := by decide) :
    word w j hj = word v j hj := congrArg (Value.get 64) (h j hj j0 j1 j20 j21)

private theorem b128_test (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (i count : Nat)
    (cnt : count ≤ 32) (bound : i ≤ 33) (ix : word v 0 = BitVec.ofNat 64 i)
    (end_ : word v 3 = BitVec.ofNat 64 count) :
    ∃ w, (blk 128 Fn.alloc_slot.b128 v m s).blockStep image = .next
      (if i ≤ count then blk 127 Fn.alloc_slot.b127 w m s else blk 129 Fn.alloc_slot.b129 w m s) ∧
      (∀ j (hj : j < Reg.count), j ≠ 20 → j ≠ 21 → w[j] = v[j]) := by
  have test : ∀ c, c ≤ 32 → ∀ k, k ≤ 33 →
      (let f := cmpSpec ((BitVec.ofNat 64 c).setWidth 32) ((BitVec.ofNat 64 k).setWidth 32)
       (f.SF == f.OF) = decide (k ≤ c)) := by decide
  unfold word at ix end_
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b128_eval]
  simp only [ix, end_, test _ cnt _ bound, decide_eq_true_eq]
  split
  all_goals
    refine ⟨?_, ?step, ?keep⟩
    case step => alloc_slot_jump
    case keep => alloc_slot_regs

private theorem b127_clear (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (p step : BitVec 64) (i : Nat) (bound : i ≤ 32) (ix : word v 0 = BitVec.ofNat 64 i)
    (at_ : word v 1 = p) (stride : word v 13 = step) (wr : Writable image.code m p 1) :
    ∃ w, (blk 127 Fn.alloc_slot.b127 v m s).blockStep image = .next
      (blk 128 Fn.alloc_slot.b128 w (memStore m p (0 : BitVec 8)) s) ∧
      word w 0 = BitVec.ofNat 64 (i+1) ∧ word w 1 = p + step ∧ LoopKept v w := by
  unfold word at ix at_ stride
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b127_eval]
  simp only [ix, at_, stride, wr, ↓reduceIte]
  refine ⟨?_, ?jump, ?index, ?addr, ?keep⟩
  case jump => alloc_slot_jump
  case index =>
    change (((BitVec.ofNat 64 i).setWidth 32 + 1).setWidth 64) = _
    exact (show ∀ i, i ≤ 32 → (((BitVec.ofNat 64 i).setWidth 32 + 1).setWidth 64) = BitVec.ofNat 64 (i+1) by decide) i bound
  case addr => rfl
  case keep => alloc_slot_regs

private theorem b129_indices (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (count : Nat)
    (pos : 0 < count) (cnt : count ≤ 32) (c : word v 3 = BitVec.ofNat 64 count) :
    ∃ w, (blk 129 Fn.alloc_slot.b129 v m s).blockStep image = .next (blk 69 Fn.alloc_slot.b69 w m s) ∧
      word w 7 = BitVec.ofNat 64 (count-1) ∧ word w 8 = BitVec.ofNat 64 (count-1) ∧
      ∀ j (hj : j < Reg.count), j ≠ 7 → j ≠ 8 → w[j] = v[j] := by
  unfold word at c
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b129_eval]
  simp only [c]
  refine ⟨?_, ?jump, ?active, ?last, ?keep⟩
  case jump => alloc_slot_jump
  case active =>
    change ((BitVec.ofNat 64 count - 1).setWidth 32).setWidth 64 = _
    exact (show ∀ c, c ≤ 32 → 0 < c → ((BitVec.ofNat 64 c - 1).setWidth 32).setWidth 64 = BitVec.ofNat 64 (c-1) by decide) _ cnt pos
  case last =>
    change ((BitVec.ofNat 64 count - 1).setWidth 32).setWidth 64 = _
    exact (show ∀ c, c ≤ 32 → 0 < c → ((BitVec.ofNat 64 c - 1).setWidth 32).setWidth 64 = BitVec.ofNat 64 (c-1) by decide) _ cnt pos
  case keep => alloc_slot_regs

/-- The byte four bytes before the slot boundary at index `i`. -/
def boundaryAt (base : BitVec 64) (stride i : Nat) : BitVec 64 :=
  base + 12 + BitVec.ofNat 64 (stride*i)

private theorem boundaryNext (base : BitVec 64) (stride i : Nat) :
    boundaryAt base stride i + BitVec.ofNat 64 stride = boundaryAt base stride (i+1) := by
  rw [boundaryAt, boundaryAt, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

def clearBoundaries (base : BitVec 64) (stride : Nat) : Nat → Nat → KernelData → KernelData
  | 0, _, m => m
  | n+1, i, m => clearBoundaries base stride n (i+1) (memStore m (boundaryAt base stride i) (0 : BitVec 8))

def boundaryWrites (base : BitVec 64) (stride : Nat) : Nat → Nat → List ProvableZdr.Llama2c.Range
  | 0, _ => []
  | n+1, i => (boundaryAt base stride i,1) :: boundaryWrites base stride n (i+1)

theorem clearBoundaries_kept (m : KernelData) (base : BitVec 64) (stride n i : Nat) :
    KeptBytes m (clearBoundaries base stride n i m) (boundaryWrites base stride n i) := by
  induction n generalizing i m with
  | zero => exact .refl _ _
  | succ n ih => exact (KeptBytes.store m (boundaryAt base stride i) (0 : BitVec 8)).trans (ih _ _)

private theorem sentinelLoop (base : BitVec 64) (stride count n i : Nat) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) (limit : count ≤ 32) (total : i+n = count+1)
    (write : ∀ j, i ≤ j → j ≤ count → Writable image.code m (boundaryAt base stride j) 1)
    (ix : word v 0 = BitVec.ofNat 64 i) (at_ : word v 1 = boundaryAt base stride i)
    (step : word v 13 = BitVec.ofNat 64 stride) (cnt : word v 3 = BitVec.ofNat 64 count) :
    ∃ w, StepsLe image (8*n+4) (blk 128 Fn.alloc_slot.b128 v m s)
        (blk 129 Fn.alloc_slot.b129 w (clearBoundaries base stride n i m) s) ∧ LoopKept v w := by
  induction n generalizing i v m with
  | zero =>
    obtain ⟨w,test,keep⟩ := b128_test v m s i count limit (by omega) ix cnt
    rw [ite_eq_right (by omega : ¬i ≤ count)] at test
    exact ⟨w, StepsLe.blockAt (n := 4) func_alloc_slot test (by decide),
      fun j hj _ _ sf of_ => keep j hj sf of_⟩
  | succ n ih =>
    have le : i ≤ count := by omega
    obtain ⟨a,test,keep⟩ := b128_test v m s i count limit (by omega) ix cnt
    rw [ite_eq_left le] at test
    have w (j : Nat) (hj : j < Reg.count := by decide) (sf : j ≠ 20 := by decide)
        (of_ : j ≠ 21 := by decide) : word a j hj = word v j hj :=
      congrArg (Value.get 64) (keep j hj sf of_)
    obtain ⟨b,store,ixB,atB,kB⟩ := b127_clear a m s _ _ i (by omega) ((w 0).trans ix)
      ((w 1).trans at_) ((w 13).trans step) (write i (Nat.le_refl _) le)
    obtain ⟨u,path,kU⟩ := ih (i+1) b _ (by omega)
      (fun j lo hi => (write j (by omega) hi).memStore _ _) ixB (atB.trans (boundaryNext _ _ _))
      ((kB.word 13).trans ((w 13).trans step)) ((kB.word 3).trans ((w 3).trans cnt))
    refine ⟨u, (((StepsLe.blockAt (n := 4) func_alloc_slot test (by decide)).trans
      (StepsLe.blockAt (n := 4) func_alloc_slot store (by decide))).trans path).mono (by omega), ?_⟩
    exact fun j hj z p sf of_ => (kU j hj z p sf of_).trans ((kB j hj z p sf of_).trans (keep j hj sf of_))

/-- Starting at the first loop test on a nested group, clear every check byte
including the last and enter the common initializer with both indices equal to count minus one. -/
theorem nested_sentinels (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (base : BitVec 64)
    (stride count : Nat) (pos : 0 < count) (limit : count ≤ 32)
    (write : ∀ j, j ≤ count → Writable image.code m (boundaryAt base stride j) 1)
    (zero : word v 0 = 0) (first : word v 1 = base+12) (step : word v 13 = BitVec.ofNat 64 stride)
    (cnt : word v 3 = BitVec.ofNat 64 count) :
    ∃ w, StepsLe image 272 (blk 128 Fn.alloc_slot.b128 v m s)
        (blk 69 Fn.alloc_slot.b69 w (clearBoundaries base stride (count+1) 0 m) s) ∧
      word w 7 = BitVec.ofNat 64 (count-1) ∧ word w 8 = BitVec.ofNat 64 (count-1) ∧
      ∀ j (hj : j < Reg.count), j ≠ 0 → j ≠ 1 → j ≠ 7 → j ≠ 8 → j ≠ 20 → j ≠ 21 → w[j] = v[j] := by
  obtain ⟨a,path,k⟩ := sentinelLoop base stride count (count+1) 0 v m s limit (by omega)
    (fun j _ h => write j h) zero (by simpa [boundaryAt] using first) step cnt
  obtain ⟨w,done_,active,last,kept⟩ := b129_indices a _ s count pos limit ((k.word 3).trans cnt)
  refine ⟨w, (path.trans (StepsLe.blockAt (n := 4) func_alloc_slot done_ (by decide))).mono (by omega),
    active,last,?_⟩
  exact fun j hj z p a b sf of_ => (kept j hj a b).trans (k j hj z p sf of_)

end ProvableZdr.Mallocng.AllocSlot
