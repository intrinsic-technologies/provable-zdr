import ProvableZdr.Llama2c.Compute.Forward.FFN.Reciprocal
import ProvableZdr.Llama2c.Compute.Forward.VectorLoops
import ProvableZdr.Llama2c.Img.Evals75

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000

def rowWeights (v : Regs) (m : KernelData) := word v 5+memLoad m (word v 4+200) 64

/-- Both compiled overlap checks select the packed FFN scale loop: the
    destination is disjoint from the layer's weight row and the residual x. -/
theorem pack {v m} (slot : Readable m (word v 4+200) 8) (limit : Readable m (word v 4+192) 4)
    (bound : memLoad m (word v 4+192) 32=4095) (width : word v 9=128)
    (weights : Readable m (rowWeights v m) 16384) (x : Readable m (word v 14) 16384)
    (dst : Writable Img.image.code m (word v 3) 16384)
    (weightApart : NumDisjoint (rowWeights v m,16384) (word v 3,16384))
    (xApart : NumDisjoint (word v 14,16384) (word v 3,16384)) :
    ∃ w, StepsLe Img.image 24 (atBlock 120 (b120 π) v m) (atBlock 123 (b123 π) w m) ∧
      RootRegs v w ∧ word w 7=memLoad m (word v 4+200) 64 := by
  have distinct := VectorLoops.noOverlap (by decide : 16≤16384) weights.1 dst.1 weightApart
  have first : ∃ a, (atBlock 120 (b120 π) v m).blockStep Img.image=.next (atBlock 121 (b121 π) a m) ∧
      RootRegs v a ∧ word a 7=memLoad m (word v 4+200) 64 := by
    simp only [rowWeights,word] at distinct slot
    unfold atBlock; rw [Thread.blockStep_enter lookup,b120_eval]
    simp only [slot,distinct,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,width⟩,rfl⟩
  obtain ⟨a,test,ra,off⟩ := first
  have xa : word a 14=word v 14 := ra.regs.2.2.2.2.1
  have distinctX := VectorLoops.noOverlap (by decide : 16≤16384) x.1 dst.1 xApart
  rw [← xa,← ra.regs.1] at distinctX
  have second : ∃ b, (atBlock 121 (b121 π) a m).blockStep Img.image=.next (atBlock 122 (b122 π) b m) ∧
      RootRegs a b ∧ b[7]=a[7] := by
    simp only [word] at distinctX
    unfold atBlock; rw [Thread.blockStep_enter lookup,b121_eval]
    simp only [distinctX,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ra.width⟩,rfl⟩
  obtain ⟨b,overlap,rb,bi⟩ := second
  have sp : word b 4=word v 4 := rb.sp.trans ra.sp
  have rd : Readable m (Value.get 64 b[4]+192) 4 := by
    change Readable m (word b 4+192) 4; rw [sp]; exact limit
  have size : memLoad m (Value.get 64 b[4]+192) 32=4095 := by
    change memLoad m (word b 4+192) 32=4095; rw [sp]; exact bound
  have third : ∃ w, (atBlock 122 (b122 π) b m).blockStep Img.image=.next (atBlock 123 (b123 π) w m) ∧
      RootRegs b w ∧ w[7]=b[7] := by
    unfold atBlock; rw [Thread.blockStep_enter lookup,b122_eval]
    simp only [rd,size,show ((cmpSpec (4095 : BitVec 32) 2).CF || (cmpSpec (4095 : BitVec 32) 2).ZF)=false by decide,
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rb.width⟩,rfl⟩
  obtain ⟨w,check,rw',wi⟩ := third
  have a1 := StepsLe.blockAt lookup test (by decide : max 1 (counts 120).length≤8)
  have a2 := StepsLe.blockAt lookup overlap (by decide : max 1 (counts 121).length≤8)
  have a3 := StepsLe.blockAt lookup check (by decide : max 1 (counts 122).length≤8)
  exact ⟨w,(a1.trans a2).trans a3,⟨rw'.sp.trans sp,(ra.regs.trans rb.regs).trans rw'.regs,rw'.width⟩,
    (congrArg (Value.get 64) (wi.trans bi)).trans off⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
