import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.Inv
import ProvableZdr.Llama2c.Img.Evals187

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word savedControls)

def ParentResumeKept (v w : Regs) : Prop :=
  word w 3=word v 3 ∧ word w 4=word v 4 ∧ word w 5=word v 5 ∧ word w 12=word v 12 ∧
  word w 13=word v 13 ∧ word w 14=word v 14 ∧ word w 15=word v 15 ∧
  w[22]=v[22] ∧ savedControls w=savedControls v

/-- Restore the child count and parent class after the recursive call, and take the return value's sign branch. -/
theorem b102_resume (v : Regs) (m : KernelData) (fs : List (Frame KernelData)) (sc : BitVec 32)
    (count : BitVec 64) (r4 : Readable m (word v 4+16) 4) (r8 : Readable m (word v 4+24) 8)
    (classWord : memLoad m (word v 4+16) 32=sc) (countWord : memLoad m (word v 4+24) 64=count) :
    let idx := (word v 0).setWidth 32
    ∃ w, (blk 102 Fn.alloc_slot.b102 v m fs).blockStep image=.next
      (if idx.msb then blk 106 Fn.alloc_slot.b106 w m fs else blk 103 Fn.alloc_slot.b103 w m fs) ∧
      (word w 1).setWidth 32=idx ∧ word w 2=count ∧ (word w 7).setWidth 32=sc ∧
      word w 8=sizeClassesAddr ∧ ParentResumeKept v w := by
  intro idx
  have addr : place_alloc_slot.pc Fn.alloc_slot.code 447+7+(place_alloc_slot.rel32 Fn.alloc_slot.code 13).signExtend 64=sizeClassesAddr := by decide +kernel
  unfold word at r4 r8 classWord countWord
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b102_eval]
  simp only [r4,r8,classWord,countWord,addr,Refine.testFlags_SF,BitVec.and_self,↓reduceIte]
  by_cases neg : idx.msb=true
  all_goals
    simp only [idx,word] at neg ⊢
    simp only [neg,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?index,?count,?classWord,?table,?keep⟩
    case jump => alloc_slot_jump
    case index => change (idx.setWidth 64).setWidth 32=idx; simp
    case count => rfl
    case classWord => change (sc.setWidth 64).setWidth 32=sc; simp
    case table => rfl
    case keep => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Mallocng.AllocSlot
