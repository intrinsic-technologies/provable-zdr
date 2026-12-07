import ProvableZdr.Mallocng.Malloc.OffsetReduce

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
open AllocSlot (cycleOffset slackMask)

theorem ReduceKeeps.trans {v w u : Regs} (a : ReduceKeeps v w) (b : ReduceKeeps w u) : ReduceKeeps v u :=
  fun i hi a1 a2 a8 cf => (b i hi a1 a2 a8 cf).trans (a i hi a1 a2 a8 cf)

theorem ReduceKeeps.word {v w : Regs} (h : ReduceKeeps v w) (i : Nat) (hi : i<Reg.count := by decide)
    (a1 : i ≠ 1 := by decide) (a2 : i ≠ 2 := by decide) (a8 : i ≠ 8 := by decide) (cf : i ≠ 16 := by decide) :
    word w i hi = word v i hi := congrArg (Value.get 64) (h i hi a1 a2 a8 cf)

/-- All three offset-reduction paths reach the displacement test with the
same offset function used in the user-slot geometry. The assertion cannot trap. -/
theorem reduce_run (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (a slack : Nat)
    (byte : a<256) (bounded : slack<2^64) (off : (word v 2).setWidth 32=BitVec.ofNat 32 a)
    (room : word v 7=BitVec.ofNat 64 slack) (half : word v 1 >>> 5=BitVec.ofNat 64 (slack/2)) :
    ∃ w, StepsLe image 56 (blk 60 Fn.__libc_malloc_impl.b60 v m st) (blk 64 Fn.__libc_malloc_impl.b64 w m st) ∧
      (word w 2).setWidth 32=BitVec.ofNat 32 (cycleOffset a slack) ∧ ReduceKeeps v w := by
  obtain ⟨u,test,at1,at2,ku⟩ := b60_offsetWithin v m st a slack byte bounded off room
  have offset := (congrArg (BitVec.setWidth 32) at2).trans off
  have half' : word u 1 >>> 5 = BitVec.ofNat 64 (slack/2) := at1 ▸ half
  by_cases base : a≤slack
  · rw [ite_eq_left base] at test
    exact ⟨u,StepsLe.blockAt (n:=56) func_malloc test (by decide),
      by simpa [cycleOffset,Nat.mod_eq_of_lt byte,base] using offset,ku⟩
  · rw [ite_eq_right base] at test
    have path := StepsLe.blockAt (n:=8) func_malloc test (by decide)
    let d := a &&& slackMask slack
    obtain ⟨w,reduce,val32,kw⟩ := b61_maskOffset u m st a slack byte (by omega) offset ((ku.word 7).trans room) half'
    by_cases fits : d≤slack
    · rw [ite_eq_left fits] at reduce
      change a &&& slackMask slack ≤ slack at fits
      exact ⟨w,(path.trans (StepsLe.blockAt (n:=32) func_malloc reduce (by decide))).mono (by decide),
        by simpa only [cycleOffset,Nat.mod_eq_of_lt byte,ite_eq_right base,ite_eq_left fits] using val32,ku.trans kw⟩
    · rw [ite_eq_right fits] at reduce
      have result : cycleOffset a slack=d-(slack+1) := by
        simp only [cycleOffset,Nat.mod_eq_of_lt byte,ite_eq_right base,ite_eq_right fits,d]
      have bounds := AllocSlot.cycleOffset_bounds a slack
      rw [result] at bounds
      have small : d<256 := Nat.lt_of_le_of_lt Nat.and_le_left byte
      obtain ⟨y,last,answer,ky⟩ := b62_subOffset w m st d slack small (by omega) bounds.1 val32
        (((ku.trans kw).word 7).trans room)
      exact ⟨y,(path.trans (StepsLe.blockAt (n:=32) func_malloc reduce (by decide))).trans
        (StepsLe.blockAt (n:=16) func_malloc last (by decide)),by rwa [result],(ku.trans kw).trans ky⟩

end ProvableZdr.Mallocng.Malloc
