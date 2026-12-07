import ProvableZdr.Mallocng.AllocSlot.CounterState
import ProvableZdr.Llama2c.Img.Evals184

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

private theorem seq54 : (Fn.alloc_slot.ir place_alloc_slot).blocks 54 = some (Fn.alloc_slot.b54 place_alloc_slot) := rfl
private theorem seq79 : (Fn.alloc_slot.ir place_alloc_slot).blocks 79 = some (Fn.alloc_slot.b79 place_alloc_slot) := rfl
private theorem seq80 : (Fn.alloc_slot.ir place_alloc_slot).blocks 80 = some (Fn.alloc_slot.b80 place_alloc_slot) := rfl
private theorem seq81 : (Fn.alloc_slot.ir place_alloc_slot).blocks 81 = some (Fn.alloc_slot.b81 place_alloc_slot) := rfl

private theorem seqStart (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 78 Fn.alloc_slot.b78 v m s).blockStep image = .next (blk 80 Fn.alloc_slot.b80 w m s) ∧
      word w 0 = unmapSeq 0 ∧ word w 2 = unmapSeq 32 ∧ CounterRegs v w := by
  have pc : place_alloc_slot.pc Fn.alloc_slot.code 347 + 7 + (place_alloc_slot.rel32 Fn.alloc_slot.code 8).signExtend 64 =
      unmapSeq 0 := by decide +kernel
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b78_eval, pc]
  exact ⟨_, mapLocal seq80 _ _ _ _, BitVec.setWidth_eq _, (BitVec.setWidth_eq _).trans (unmapSeq_add 0 32), rfl, rfl⟩

private theorem seqTest (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 80 Fn.alloc_slot.b80 v m s).blockStep image = .next
      (if word v 0 = word v 2 then blk 81 Fn.alloc_slot.b81 w m s else blk 79 Fn.alloc_slot.b79 w m s) ∧
      word w 0 = word v 0 ∧ word w 2 = word v 2 ∧ CounterRegs v w := by
  have out := Fn.alloc_slot.b80_eval image.code m place_alloc_slot v
  simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne] at out
  by_cases eq : word v 0 = word v 2
  · simp only [ite_eq_left eq]
    unfold word at eq
    simp only [eq, ne_self_iff_false, ite_false] at out
    rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, mapLocal seq81 _ _ _ _, rfl, rfl, rfl, rfl⟩
  · simp only [ite_eq_right eq]
    unfold word at eq
    rw [ite_eq_left eq] at out
    rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, mapLocal seq79 _ _ _ _, rfl, rfl, rfl, rfl⟩

private theorem seqPair {E H entry m} (v : Regs) (s : List (Frame KernelData)) (i : Nat)
    (state : CounterState E H entry m) (code : E.code = image.code) (small : i+2 ≤ 32)
    (current : word v 0 = unmapSeq i) :
    ∃ w z, (blk 79 Fn.alloc_slot.b79 v m s).blockStep image = .next (blk 80 Fn.alloc_slot.b80 w z s) ∧
      word w 0 = unmapSeq (i+2) ∧ word w 2 = word v 2 ∧ CounterRegs v w ∧ CounterState E H entry z := by
  let m' := memStore m (unmapSeq i) (0 : BitVec 8)
  have one : CounterState E H entry m' := state.put (k:=0x350+i) (by omega) (by omega) (0 : BitVec 8)
  have wr := (state.byte code (0x350+i) (by unfold ctxSize; omega)).2
  have wr' := (one.byte code (0x350+(i+1)) (by unfold ctxSize; omega)).2
  change Writable image.code m (unmapSeq i) 1 at wr
  change Writable image.code m' (unmapSeq (i+1)) 1 at wr'
  have after := one.put (k:=0x350+(i+1)) (by omega) (by omega) (0 : BitVec 8)
  have out := Fn.alloc_slot.b79_eval image.code m place_alloc_slot v
  unfold word at current
  dsimp only at out
  rw [current, show unmapSeq i + 1 = unmapSeq (i+1) from unmapSeq_add i 1, ite_eq_left wr, ite_eq_left wr'] at out
  rw [Thread.blockStep_enter func_alloc_slot, out]
  exact ⟨_, _, mapLocal seq80 _ _ _ _, (BitVec.setWidth_eq _).trans (unmapSeq_add i 2), rfl, ⟨rfl, rfl⟩, after⟩

private theorem seqFinish (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 81 Fn.alloc_slot.b81 v m s).blockStep image = .next (blk 54 Fn.alloc_slot.b54 w m s) ∧
      word w 0 = 1 ∧ CounterRegs v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b81_eval]
  exact ⟨_, mapLocal seq54 _ _ _ _, rfl, rfl, rfl⟩

private theorem seqLoop {E H entry} (code : E.code = image.code) (s : List (Frame KernelData))
    (n : Nat) (fit : n ≤ 16) (v : Regs) (m : KernelData) (state : CounterState E H entry m)
    (current : word v 0 = unmapSeq (32-2*n)) (stop : word v 2 = unmapSeq 32) :
    ∃ w z, StepsLe image (16*n+16) (blk 80 Fn.alloc_slot.b80 v m s) (blk 54 Fn.alloc_slot.b54 w z s) ∧
      word w 0 = 1 ∧ CounterRegs v w ∧ CounterState E H entry z := by
  induction n generalizing v m with
  | zero =>
    obtain ⟨u, test, _, _, ku⟩ := seqTest v m s
    rw [ite_eq_left (current.trans stop.symm)] at test
    obtain ⟨w, next, one, kw⟩ := seqFinish u m s
    exact ⟨w, m, (StepsLe.blockAt (n:=8) func_alloc_slot test (by decide)).trans
      (StepsLe.blockAt (n:=8) func_alloc_slot next (by decide)), one, ku.trans kw, state⟩
  | succ n ih =>
    let i := 32-2*(n+1)
    have within : i+2 ≤ 32 := by dsimp [i]; omega
    have ne : unmapSeq i ≠ unmapSeq 32 := (show ∀ k, k<32 → unmapSeq k ≠ unmapSeq 32 by decide +kernel) i (by omega)
    obtain ⟨u, test, ptr, end_, ku⟩ := seqTest v m s
    rw [ite_eq_right (by rw [current, stop]; exact ne)] at test
    obtain ⟨x, z, next, advance, last, kx, after⟩ := seqPair u s i state code within (ptr.trans current)
    obtain ⟨w, z', rest, one, kw, final⟩ := ih (by omega) x z after
      (by rw [advance]; congr 1; dsimp [i]; omega) (last.trans (end_.trans stop))
    exact ⟨w, z', (((StepsLe.blockAt (n:=8) func_alloc_slot test (by decide)).trans
      (StepsLe.blockAt (n:=8) func_alloc_slot next (by decide))).trans rest).mono (by omega), one, ku.trans (kx.trans kw), final⟩

/-- The sequence rollover resets the 32 unmap-history bytes in sixteen
loop iterations and sets the next sequence byte to one. -/
theorem sequence_rollover {E H entry m} (v : Regs) (s : List (Frame KernelData))
    (state : CounterState E H entry m) (code : E.code = image.code) :
    ∃ w z, StepsLe image 280 (blk 78 Fn.alloc_slot.b78 v m s) (blk 54 Fn.alloc_slot.b54 w z s) ∧
      word w 0 = 1 ∧ CounterRegs v w ∧ CounterState E H entry z := by
  obtain ⟨u, open_, at0, last, ku⟩ := seqStart v m s
  obtain ⟨w, z, rest, one, kw, final⟩ := seqLoop code s 16 (by decide) u m state at0 last
  exact ⟨w, z, (StepsLe.blockAt (n:=8) func_alloc_slot open_ (by decide)).trans rest, one, ku.trans kw, final⟩

end ProvableZdr.Mallocng.AllocSlot
