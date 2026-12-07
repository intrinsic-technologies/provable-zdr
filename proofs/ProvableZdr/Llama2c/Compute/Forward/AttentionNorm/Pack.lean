import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Reciprocal
import ProvableZdr.Llama2c.Compute.Forward.VectorLoops
import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.ScalePhase

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000

/-- Select the packed attention scale loop from the actual dimension word,
    both nonoverlap comparisons, and the unsigned test of the element count. -/
theorem pack {v m} (width : Readable m (word v 4+92) 4) (dim : memLoad m (word v 4+92) 32=4096)
    (bound : (word v 9).setWidth 32=4095) (x : Readable m (word v 14) 16384)
    (weights : Readable m (word v 12+word v 10) 16384) (dst : Writable Img.image.code m (word v 3) 16384)
    (apartW : NumDisjoint (word v 12+word v 10,16384) (word v 3,16384))
    (apartX : NumDisjoint (word v 14,16384) (word v 3,16384)) :
    ∃ w, StepsLe Img.image 15 (atBlock 15 (b15 π) v m) (atBlock 19 (b19 π) w m) ∧
      Held v w ∧ (word w 7).setWidth 32=4096 := by
  have first : ∃ a, (atBlock 15 (b15 π) v m).blockStep Img.image=.next (atBlock 16 (b16 π) a m) ∧
      Held v a ∧ (word a 7).setWidth 32=4096 := by
    simp only [word] at width dim
    unfold atBlock; rw [Thread.blockStep_enter lookup,b15_eval]
    simp only [width,dim,↓reduceIte,show (cmpSpec (4096 : BitVec 32) 1).ZF=false by decide,
      Bool.false_eq_true,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
    · rfl
  obtain ⟨a,load,ra,edi⟩ := first
  have distinct := VectorLoops.noOverlap (by decide : 16≤16384) weights.1 dst.1 apartW
  rw [← ra.kept.2.2.1,← ra.r10,← ra.kept.1] at distinct
  have second : ∃ b, (atBlock 16 (b16 π) a m).blockStep Img.image=.next (atBlock 17 (b17 π) b m) ∧
      Held a b ∧ b[7]=a[7] := by
    simp only [word] at distinct
    unfold atBlock; rw [Thread.blockStep_enter lookup,b16_eval]
    simp only [distinct,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
    · rfl
  obtain ⟨b,check,rb,eb⟩ := second
  have ab := ra.trans rb
  have disX := VectorLoops.noOverlap (by decide : 16≤16384) x.1 dst.1 apartX
  rw [← ab.kept.2.2.2.2.1,← ab.kept.1] at disX
  have third : ∃ c, (atBlock 17 (b17 π) b m).blockStep Img.image=.next (atBlock 18 (b18 π) c m) ∧
      Held b c ∧ c[7]=b[7] := by
    simp only [word] at disX
    unfold atBlock; rw [Thread.blockStep_enter lookup,b17_eval]
    simp only [disX,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
    · rfl
  obtain ⟨c,checkX,rc,ec⟩ := third
  have ac := ab.trans rc
  have lim := ac.r9.trans bound
  have last : ∃ w, (atBlock 18 (b18 π) c m).blockStep Img.image=.next (atBlock 19 (b19 π) w m) ∧
      Held c w ∧ w[7]=c[7] := by
    simp only [word] at lim
    unfold atBlock; rw [Thread.blockStep_enter lookup,b18_eval]
    simp only [lim,show ((cmpSpec (4095 : BitVec 32) 2).CF || (cmpSpec (4095 : BitVec 32) 2).ZF)=false by decide,
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
    · rfl
  obtain ⟨w,count,rw',ew⟩ := last
  have a1 := StepsLe.blockAt lookup load (by decide : max 1 (counts 15).length≤3)
  have a2 := StepsLe.blockAt lookup check (by decide : max 1 (counts 16).length≤5)
  have a3 := StepsLe.blockAt lookup checkX (by decide : max 1 (counts 17).length≤5)
  have a4 := StepsLe.blockAt lookup count (by decide : max 1 (counts 18).length≤2)
  exact ⟨w,((a1.trans a2).trans a3).trans a4,ac.trans rw',
    (congrArg (fun z => (Value.get 64 z).setWidth 32) ((ew.trans ec).trans eb)).trans edi⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
