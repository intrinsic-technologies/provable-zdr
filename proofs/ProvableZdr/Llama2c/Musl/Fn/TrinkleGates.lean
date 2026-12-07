import ProvableZdr.Llama2c.Musl.Fn.Trinkle
import ProvableZdr.Llama2c.Img.Evals473
import ProvableZdr.Llama2c.Img.Evals475

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

local macro "finish_branch" : tactic => `(tactic|
  (simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.trinkle.ir,Table.reduceGet?,
    Option.map_some,Thread.Outcome.ofOption_some]
   exact ⟨_,rfl,Keep.refl _,rfl⟩))

def countMem (v : Regs) (m : KernelData) := memStore m (word v 4+60) ((word v 5).setWidth 32)

theorem guard (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (write : Writable code m (word v 4+60) 4) :
    ∃ w, (block 4 Fn.trinkle.b4 v m s).blockStep image = .next
      (if word v 15 = 1 then block 18 Fn.trinkle.b18 w (countMem v m) s
       else block 5 Fn.trinkle.b5 w (countMem v m) s) ∧ Keep v w ∧ w[22]=v[22] := by
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b4_eval]
  dsimp only
  erw [ite_eq_left write,cmpSpec_ZF]
  unfold word
  by_cases one : v[15].get 64=1 <;> simp only [beq_iff_eq,one,↓reduceIte] <;> finish_branch

theorem highZero (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (read : Readable m (word v 4+8) 8) (zero : memLoad m (word v 4+8) 64 = 0) :
    ∃ w, (block 18 Fn.trinkle.b18 v m s).blockStep image = .next (block 19 Fn.trinkle.b19 w m s) ∧
      Keep v w ∧ w[22]=v[22] := by
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b18_eval]
  unfold word at read zero
  simp only [read,zero,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  finish_branch

theorem stepsonResult (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (block 6 Fn.trinkle.b6 v m s).blockStep image = .next
      (if ((word v 0).setWidth 32).toInt ≤ 0 then block 19 Fn.trinkle.b19 w m s
       else block 7 Fn.trinkle.b7 w m s) ∧ Keep v w ∧ w[22]=v[22] := by
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b6_eval]
  unfold word
  have signed (x : BitVec 32) : ((testFlags (x &&& x)).ZF.getD false ||
      (testFlags (x &&& x)).SF.getD false != (testFlags (x &&& x)).OF.getD false) =
      decide (x.toInt ≤ 0) := by
    simp only [BitVec.and_self,Refine.testFlags_ZF,Refine.testFlags_SF,Refine.testFlags_OF,
      Bool.bne_false,BitVec.msb_eq_toInt]
    exact Refine.beq_or_toInt_lt x 0
  rw [signed]
  by_cases stop : ((v[0].get 64).setWidth 32).toInt ≤ 0 <;>
    simp only [stop,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> finish_branch

theorem trustStep (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (block 7 Fn.trinkle.b7 v m s).blockStep image = .next
      (if (word v 14).setWidth 32 &&& 1 = 0 then block 8 Fn.trinkle.b8 w m s
       else block 13 Fn.trinkle.b13 w m s) ∧ Keep v w ∧ w[22]=v[22] := by
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b7_eval]
  unfold word
  have eq (x : BitVec 32) : (andFlags x).ZF.getD false = (x == 0) := rfl
  rw [eq]
  by_cases zero : (v[14].get 64).setWidth 32 &&& 1 = 0
  · simp only [zero,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]; finish_branch
  · simp only [beq_eq_false_iff_ne.mpr zero,zero,Bool.not_false,↓reduceIte]; finish_branch

theorem rankTest (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (block 8 Fn.trinkle.b8 v m s).blockStep image = .next
      (if ((word v 12).setWidth 32).toInt ≤ 1 then block 13 Fn.trinkle.b13 w m s
       else block 9 Fn.trinkle.b9 w m s) ∧ Keep v w ∧ w[22]=v[22] := by
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b8_eval,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
  unfold word
  change ∃ w, Thread.transfer _ _ _ _ (if decide (((v[12].get 64).setWidth 32).toInt ≤ 1) then _ else _) = _ ∧ _
  by_cases leaf : ((v[12].get 64).setWidth 32).toInt ≤ 1 <;>
    simp only [leaf,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> finish_branch

/-- Both child comparisons stop on equality. A negative right-child result
continues to the left comparison, and a negative left-child result admits descent. -/
theorem childResult (right : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (if right then block 10 Fn.trinkle.b10 v m s else block 12 Fn.trinkle.b12 v m s).blockStep image = .next
      (if ((word v 0).setWidth 32).toInt < 0 then
         if right then block 11 Fn.trinkle.b11 w m s else block 13 Fn.trinkle.b13 w m s
       else block 21 Fn.trinkle.b21 w m s) ∧ Keep v w ∧ w[22]=v[22] := by
  cases right <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [Thread.blockStep_enter lookup]
    first | rw [Fn.trinkle.b10_eval] | rw [Fn.trinkle.b12_eval]
    unfold word
    rw [BitVec.and_self,Refine.testFlags_SF,BitVec.msb_eq_toInt]
    by_cases neg : ((v[0].get 64).setWidth 32).toInt < 0 <;>
      simp only [neg,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;>
      finish_branch

theorem finishTest (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (block 19 Fn.trinkle.b19 v m s).blockStep image = .next
      (if (word v 14).setWidth 32 = 0 then block 21 Fn.trinkle.b21 w m s
       else block 20 Fn.trinkle.b20 w m s) ∧ Keep v w ∧ w[22]=v[22] := by
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b19_eval,BitVec.and_self,Refine.testFlags_ZF]
  unfold word
  by_cases zero : (v[14].get 64).setWidth 32 = 0 <;> simp only [beq_iff_eq,zero,↓reduceIte] <;> finish_branch

end ProvableZdr.Llama2c.Trinkle
