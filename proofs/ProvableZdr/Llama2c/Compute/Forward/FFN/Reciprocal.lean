import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root.Slow
import ProvableZdr.Llama2c.Img.Evals74

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

noncomputable def epsilon := π.pc code 1079+8+(π.rel32 code 34).signExtend 64
noncomputable def one := π.pc code 791+8+(π.rel32 code 19).signExtend 64

structure RootSpace (m : KernelData) (sp : BitVec 64) : Prop where
  call : RMSNorm.Root.CallSpace m sp
  eps : Readable m epsilon 4
  one : Readable m FFN.one 4
  divisor : Readable m (sp+196) 4

structure RootRegs (v w : Regs) : Prop where
  sp : word w 4=word v 4
  regs : CalleeSavedKept v w
  width : word w 9=128

private theorem branch {v m} (p : RootSpace m (word v 4)) (mx : MxcsrMasked v) (width : word v 9=128) :
    ∃ a, (StepsLe Img.image 8 (atBlock 173 (b173 π) v m) (atBlock 119 (b119 π) a m) ∨
      StepsLe Img.image 8 (atBlock 173 (b173 π) v m) (atBlock 174 (b174 π) a m)) ∧ RootRegs v a := by
  have move : ∃ a, ((atBlock 173 (b173 π) v m).blockStep Img.image=.next (atBlock 119 (b119 π) a m) ∨
      (atBlock 173 (b173 π) v m).blockStep Img.image=.next (atBlock 174 (b174 π) a m)) ∧ RootRegs v a := by
    have eps := p.eps
    have rd := p.divisor
    change (Value.get 32 v[39]).extractLsb' 7 6=63 at mx
    simp only [word,epsilon] at eps rd
    unfold atBlock; rw [Thread.blockStep_enter lookup,b173_eval]
    extract_lets
    simp only [mx,eps,rd,↓reduceIte]
    split
    all_goals simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    · refine ⟨?_,Or.inl ?go,?_⟩
      case go => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩,width⟩
    · refine ⟨?_,Or.inr ?go,?_⟩
      case go => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩,width⟩
  obtain ⟨a,run,regs⟩ := move
  have cost : max 1 (counts 173).length≤8 := by decide
  exact ⟨a,run.imp (fun h => StepsLe.blockAt lookup h cost) (fun h => StepsLe.blockAt lookup h cost),regs⟩

/-- Evaluate the FFN RMSnorm reciprocal on both floating-point branches.
    The slow path executes sqrtf, checks its hardware return and reloads R9D. -/
theorem reciprocal {v m} (p : RootSpace m (word v 4)) (mx : MxcsrMasked v) (width : word v 9=128) :
    ∃ w n, StepsLe Img.image 24 (atBlock 173 (b173 π) v m) (atBlock 120 (b120 π) w n) ∧
      RootRegs v w ∧ KeptBytes m n (RMSNorm.Root.writes (word v 4)) := by
  obtain ⟨a,path,r⟩ := branch p mx width
  have mask := r.regs.masked mx
  rcases path with fast|slow
  · have go : ∃ w, (atBlock 119 (b119 π) a m).blockStep Img.image=.next (atBlock 120 (b120 π) w m) ∧
        word w 4=word a 4 ∧ CalleeSavedKept a w ∧ word w 9=word a 9 := by
      have rd := p.one; unfold one at rd
      change (Value.get 32 a[39]).extractLsb' 7 6=63 at mask
      unfold atBlock; rw [Thread.blockStep_enter lookup,b119_eval]
      extract_lets
      simp only [mask,rd,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls a⟩,rfl⟩
    obtain ⟨w,step,sp,regs,sz⟩ := go
    have root := StepsLe.blockAt lookup step (by decide : max 1 (counts 119).length≤8)
    exact ⟨w,m,(fast.trans root).mono (by decide),⟨sp.trans r.sp,r.regs.trans regs,sz.trans r.width⟩,KeptBytes.refl ..⟩
  · obtain ⟨b,n,call,sp,kept,saved,f⟩ := RMSNorm.Root.invoke .ffn (r.sp.symm ▸ p.call) mask
    have word' : memLoad n (Value.get 64 b[4]+8) 32=128 := by
      change memLoad n (word b 4+8) 32=128; rw [sp,saved,r.width]; rfl
    have rd : Readable n (Value.get 64 b[4]+8) 4 := by
      change Readable n (word b 4+8) 4; rw [sp,r.sp]; exact f.readable p.call.slot
    have unit : Readable n (π.pc code 1087+8+(π.rel32 code 36).signExtend 64) 4 := by
      have eq : π.pc code 1087+8+(π.rel32 code 36).signExtend 64=one := by decide +kernel
      rw [eq]; exact f.readable p.one
    have mask' := kept.masked mask
    change (Value.get 32 b[39]).extractLsb' 7 6=63 at mask'
    have go : ∃ w, (atBlock 175 (b175 π) b n).blockStep Img.image=.next (atBlock 120 (b120 π) w n) ∧
        word w 4=word b 4 ∧ CalleeSavedKept b w ∧ word w 9=128 := by
      unfold atBlock; rw [Thread.blockStep_enter lookup,b175_eval]
      extract_lets
      simp only [mask',rd,unit,word',↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls b⟩,rfl⟩
    obtain ⟨w,step,stack,regs,sz⟩ := go
    have finish := StepsLe.blockAt lookup step (by decide : max 1 (counts 175).length≤8)
    exact ⟨w,n,(slow.trans call).trans finish,⟨(stack.trans sp).trans r.sp,(r.regs.trans kept).trans regs,sz⟩,r.sp ▸ f⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
