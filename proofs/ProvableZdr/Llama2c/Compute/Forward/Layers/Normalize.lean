import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Reduction
import ProvableZdr.Llama2c.Img.Evals81
import ProvableZdr.Llama2c.Img.Evals86

namespace ProvableZdr.Llama2c.Compute.Forward.Layers
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

def saveLayer (v : Regs) (m : KernelData) := memStore m (word v 4+44) ((word v 0).setWidth 32)

omit lookup in
private theorem wide : ((cmpSpec ((4095 : BitVec 64).setWidth 32) 2).CF || (cmpSpec ((4095 : BitVec 64).setWidth 32) 2).ZF) = false := by decide

/-- At a layer boundary, save the next layer index, load its attention RMSnorm
    weights, and execute the 4,096-element reduction. -/
theorem nextReductionLive {v : Regs} {m} (wr : Writable img.code m (word v 4+44) 4)
    (weights : Readable m (word v 7+48) 8) (separate : Apart m (word v 7+48) 8 (word v 4+44) 4)
    (bound : word v 9 = 4095) (width : Readable m (word v 4+92) 4)
    (dim : memLoad m (word v 4+92) 32 = 4096) (fields : Apart m (word v 4+92) 4 (word v 4+44) 4)
    (x : Readable m (word v 14) 16384) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 25632 (atBlock 152 (b152 π) v m) (atBlock 13 (b13 π) w (saveLayer v m)) ∧
      word w 12 = memLoad m (word v 7+48) 64 ∧ word w 10 = word v 8 <<< 2 ∧
      word w 4 = word v 4 ∧ word w 14 = word v 14 ∧ w[26] = v[26] ∧
      word w 3 = word v 3 ∧ word w 9 = 4095 ∧ savedControls w = savedControls v ∧
      memLoad (saveLayer v m) (word v 4+44) 32 = (word v 0).setWidth 32 ∧
      KeptBytes m (saveLayer v m) [(word v 4+44,4)] ∧
      word w 5=word v 5 ∧ word w 8=word v 8 ∧ word w 11=word v 11 ∧ word w 13=word v 13 ∧ word w 15=word v 15 := by
  have frame : KeptBytes m (saveLayer v m) [(word v 4+44,4)] := KeptBytes.store ..
  have weightR : Readable (saveLayer v m) (word v 7+48) 8 := frame.readable weights
  have weightV : memLoad (saveLayer v m) (word v 7+48) 64 = memLoad m (word v 7+48) 64 :=
    frame.load weights.1 (by intro r hr; simp only [List.mem_singleton] at hr; exact hr ▸ separate)
  have dimension : memLoad (saveLayer v m) (word v 4+92) 32 = 4096 :=
    (frame.load width.1 (by intro r hr; simp only [List.mem_singleton] at hr; exact hr ▸ fields)).trans dim
  have move : ∃ a, (atBlock 152 (b152 π) v m).blockStep img = .next (atBlock 7 (b7 π) a (saveLayer v m)) ∧
      word a 12 = memLoad m (word v 7+48) 64 ∧ word a 10 = word v 8 <<< 2 ∧
      word a 4 = word v 4 ∧ word a 14 = word v 14 ∧ a[26] = v[26] ∧ savedControls a = savedControls v ∧
      word a 3 = word v 3 ∧ word a 9 = 4095 ∧ word a 5=word v 5 ∧
      word a 8=word v 8 ∧ word a 11=word v 11 ∧ word a 13=word v 13 ∧ word a 15=word v 15 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b152_eval]
    simp only [word,saveLayer] at wr weightR weightV bound ⊢
    simp only [wr,weightR,weightV,bound,wide,Bool.not_false,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,bound,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,step,r12,r10,sp,r14,divisor,control,bx,r9,bp,r8,r11,r13,r15⟩ := move
  have start := StepsLe.blockAt lookup step (by decide : max 1 (counts 152).length ≤ 8)
  obtain ⟨w,run,post⟩ := RMSNorm.reduce lookup .attention
    (v := a) (m := saveLayer v m) (by exact ⟨sp.symm ▸ frame.readable width,sp.symm ▸ dimension⟩)
    (by intro h; cases h) (MxcsrMasked.of_saved control mx) (r14.symm ▸ frame.readable x)
  refine ⟨w,(start.trans run).mono (by decide),(congrArg (Value.get 64) post.kept.2.2.2.1).trans r12,
    (congrArg (Value.get 64) post.r10).trans r10,(congrArg (Value.get 64) post.kept.2.1).trans sp,
    (congrArg (Value.get 64) post.kept.2.2.2.2.2.1).trans r14,post.xmm3.trans divisor,
    (congrArg (Value.get 64) post.kept.1).trans bx,(congrArg (Value.get 64) post.r9).trans r9,
    post.kept.2.2.2.2.2.2.2.trans control,?_,frame,(congrArg (Value.get 64) post.kept.2.2.1).trans bp,
    (congrArg (Value.get 64) post.r8).trans r8,(congrArg (Value.get 64) post.r11).trans r11,
    (congrArg (Value.get 64) post.kept.2.2.2.2.1).trans r13,(congrArg (Value.get 64) post.kept.2.2.2.2.2.2.1).trans r15⟩
  exact memLoad_memStore_kernel img.code m (word v 4+44) (by decide) (by decide) ((word v 0).setWidth 32) wr

theorem nextReduction {v : Regs} {m} (wr : Writable img.code m (word v 4+44) 4)
    (weights : Readable m (word v 7+48) 8) (separate : Apart m (word v 7+48) 8 (word v 4+44) 4)
    (bound : word v 9 = 4095) (width : Readable m (word v 4+92) 4)
    (dim : memLoad m (word v 4+92) 32 = 4096) (fields : Apart m (word v 4+92) 4 (word v 4+44) 4)
    (x : Readable m (word v 14) 16384) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 25632 (atBlock 152 (b152 π) v m) (atBlock 13 (b13 π) w (saveLayer v m)) ∧
      word w 12 = memLoad m (word v 7+48) 64 ∧ word w 10 = word v 8 <<< 2 ∧
      word w 4 = word v 4 ∧ word w 14 = word v 14 ∧ w[26] = v[26] ∧
      word w 3 = word v 3 ∧ word w 9 = 4095 ∧ savedControls w = savedControls v ∧
      memLoad (saveLayer v m) (word v 4+44) 32 = (word v 0).setWidth 32 ∧
      KeptBytes m (saveLayer v m) [(word v 4+44,4)] := by
  obtain ⟨w,run,row,shift,sp,x,divisor,out,count,control,idx,frame,_⟩ :=
    nextReductionLive lookup wr weights separate bound width dim fields x mx
  exact ⟨w,run,row,shift,sp,x,divisor,out,count,control,idx,frame⟩

/-- The final layer loads the global RMSnorm weights and dispatches to the
    4,096-float scan. Memory and the XMM3 divisor survive the entire path. -/
theorem finalReduction {v : Regs} {m} (weights : Readable m (word v 7+120) 8)
    (bound : word v 9 = 4095) (width : Readable m (word v 4+92) 4)
    (dim : memLoad m (word v 4+92) 32 = 4096)
    (x : Readable m (word v 14) 16384) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 25636 (atBlock 188 (b188 π) v m) (atBlock 216 (b216 π) w m) ∧
      word w 3 = memLoad m (word v 7+120) 64 ∧ word w 5 = 4096 ∧
      word w 4 = word v 4 ∧ word w 14 = word v 14 ∧ w[26] = v[26] ∧
      word w 9 = 4095 ∧ savedControls w = savedControls v := by
  have first : ∃ a, (atBlock 188 (b188 π) v m).blockStep img = .next (atBlock 189 (b189 π) a m) ∧
      word a 3 = memLoad m (word v 7+120) 64 ∧ word a 4 = word v 4 ∧ word a 14 = word v 14 ∧
      word a 9 = word v 9 ∧ a[26] = v[26] ∧ savedControls a = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b188_eval]
    simp only [word] at weights
    simp only [weights,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,s1,weightsA,sp,xA,r9,divA,ctrl⟩ := first
  have bnd := r9.trans bound
  have rd := sp.symm ▸ width
  have d := sp.symm ▸ dim
  have second : ∃ b, (atBlock 189 (b189 π) a m).blockStep img = .next (atBlock 190 (b190 π) b m) ∧
      word b 0 = 4096 ∧ word b 5 = 4096 ∧ word b 3 = word a 3 ∧ word b 4 = word a 4 ∧
      word b 14 = word a 14 ∧ b[26] = a[26] ∧ savedControls b = savedControls a ∧ word b 9 = 4095 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b189_eval]
    simp only [word] at rd d bnd
    simp only [rd,d,bnd,wide,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,bnd⟩
  obtain ⟨b,s2,acc,bp,bx,stack,source,divB,ctl,r9B⟩ := second
  have memsp := stack.trans sp
  have xB := source.trans xA
  obtain ⟨w,run,post⟩ := RMSNorm.reduce lookup .finalNorm (v := b) (m := m)
    (by exact ⟨memsp.symm ▸ width,memsp.symm ▸ dim⟩) (fun _ => acc)
    (MxcsrMasked.of_saved (ctl.trans ctrl) mx) (xB.symm ▸ x)
  have load := StepsLe.blockAt lookup s1 (by decide : max 1 (counts 188).length ≤ 4)
  have dispatch := StepsLe.blockAt lookup s2 (by decide : max 1 (counts 189).length ≤ 8)
  exact ⟨w,((load.trans dispatch).trans run).mono (by decide),
    (congrArg (Value.get 64) post.kept.1).trans (bx.trans weightsA),
    (congrArg (Value.get 64) post.kept.2.2.1).trans bp,
    (congrArg (Value.get 64) post.kept.2.1).trans memsp,
    (congrArg (Value.get 64) post.kept.2.2.2.2.2.1).trans xB,post.xmm3.trans (divB.trans divA),
    (congrArg (Value.get 64) post.r9).trans r9B,post.kept.2.2.2.2.2.2.2.trans (ctl.trans ctrl)⟩

end ProvableZdr.Llama2c.Compute.Forward.Layers
