import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Scale

namespace ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Scale
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

noncomputable def setup (p : Phase) (π : Placement) := match p with
  | .attention => atBlock 19 (b19 π) | .ffn => atBlock 123 (b123 π) | .finalNorm => atBlock 199 (b199 π)
noncomputable def afterTail (p : Phase) (π : Placement) := match p with
  | .attention => atBlock 26 (b26 π) | .ffn => atBlock 130 (b130 π) | .finalNorm => atBlock 206 (b206 π)
def weightsAt (p : Phase) (v : Regs) := match p with
  | .attention => word v 12+word v 10 | .ffn => word v 5+word v 7 | .finalNorm => word v 3

structure LiveOut (v w : Regs) : Prop where
  kept : Keep v w
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]
  xmm3 : w[26] = v[26]

private theorem LiveOut.trans {v w z} (a : LiveOut v w) (b : LiveOut w z) : LiveOut v z :=
  ⟨a.kept.trans b.kept,b.r8.trans a.r8,b.r9.trans a.r9,b.r10.trans a.r10,b.r11.trans a.r11,b.xmm3.trans a.xmm3⟩

private theorem LiveOut.destination (p : Phase) {v w} (l : LiveOut v w) : dst p w = dst p v := by
  cases p <;> first | exact congrArg (Value.get 64) l.kept.1 | exact congrArg (Value.get 64) l.kept.2.2.2.2.2.1

private def lengthWord (p : Phase) (v : Regs) (m : KernelData) : BitVec 32 := match p with
  | .attention => (word v 7).setWidth 32 | .ffn => (word v 12).setWidth 32 | .finalNorm => memLoad m (word v 4+92) 32

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem beginScale (p : Phase) {v : Regs} {m} (dim : p.tailDim v m)
    (attention : p = .attention → (word v 7).setWidth 32 = 4096) :
    ∃ a, StepsLe img 12 (setup p π v m) (start p π a m) ∧ word a 0 = 0 ∧
      word a 2 = 16384 ∧ weight p a = weightsAt p v ∧ LiveOut v a := by
  have size : lengthWord p v m = 4096 := by
    cases p
    · exact attention rfl
    · change (word v 12).setWidth 32 = 4096
      change word v 12 = 4096 at dim
      rw [dim]; decide
    · exact dim.2
  have bytes : ((lengthWord p v m >>> 2).setWidth 64 <<< 4) = 16384 := by rw [size]; decide
  have move : ∃ a, (setup p π v m).blockStep img = .next (start p π a m) ∧
      word a 0 = 0 ∧ word a 2 = 16384 ∧ weight p a = weightsAt p v ∧ LiveOut v a := by
    cases p
    all_goals
      simp only [lengthWord,word] at bytes
      simp only [Phase.tailDim,word] at dim
      try obtain ⟨rd,wd⟩ := dim
      simp only [setup,start,header,atBlock,weight,weightsAt,word]
      rw [Thread.blockStep_enter lookup]
      first | rw [b19_eval] | rw [b123_eval] | rw [b199_eval]
      first
      | simp only [rd,bytes,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      | simp only [bytes,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?step,?_,?_,?_,?_⟩
      case step => rfl
      · rfl
      · rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,step,rest⟩ := move
  refine ⟨a,?_,rest⟩
  cases p
  · exact StepsLe.blockAt lookup step (by decide : max 1 (counts 19).length ≤ 12)
  · exact StepsLe.blockAt lookup step (by decide : max 1 (counts 123).length ≤ 12)
  · exact StepsLe.blockAt lookup step (by decide : max 1 (counts 199).length ≤ 12)

private theorem skip (p : Phase) {v : Regs} {m} (dim : p.tailDim v m) :
    ∃ w, StepsLe img 10 (finish p π v m) (afterTail p π w m) ∧ LiveOut v w := by
  have tail : (cmpSpec ((4096 : BitVec 32) &&& 4294967292) 4096).ZF = true := by decide
  have tailRev : (cmpSpec (4096 : BitVec 32) (4096 &&& 4294967292)).ZF = true := by decide
  have low : ((4096 : BitVec 64).setWidth 32) = 4096 := by decide
  have move : ∃ w, (finish p π v m).blockStep img = .next (afterTail p π w m) ∧ LiveOut v w := by
    cases p
    all_goals
      simp only [Phase.tailDim,word] at dim
      try obtain ⟨rd,wd⟩ := dim
      simp only [finish,header,afterTail,atBlock]
      rw [Thread.blockStep_enter lookup]
      first | rw [b21_eval] | rw [b125_eval] | rw [b201_eval]
      first
      | simp only [rd,wd,tail,tailRev,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      | simp only [dim,low,tail,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,live⟩ := move
  refine ⟨w,?_,live⟩
  cases p
  · exact StepsLe.blockAt lookup step (by decide : max 1 (counts 21).length ≤ 10)
  · exact StepsLe.blockAt lookup step (by decide : max 1 (counts 125).length ≤ 10)
  · exact StepsLe.blockAt lookup step (by decide : max 1 (counts 201).length ≤ 10)

/-- Broadcast the coefficient, execute the packed scaling loop, and bypass
    the scalar tail. Both per-layer paths and the in-place final path scale
    exactly 4,096 floats. -/
theorem phase (p : Phase) {v m} (dim : p.tailDim v m) (attention : p = .attention → (word v 7).setWidth 32 = 4096)
    (x : Readable m (word v 14) 16384) (weights : Readable m (weightsAt p v) 16384)
    (out : Writable img.code m (dst p v) 16384) (mx : MxcsrMasked v)
    (apart : p ≠ .ffn → Apart m (word v 4+92) 4 (dst p v) 16384) :
    ∃ w n, StepsLe img 8214 (setup p π v m) (afterTail p π w n) ∧ LiveOut v w ∧ KeptBytes m n [(dst p v,16384)] := by
  obtain ⟨a,init,zero,stop,ptr,entry⟩ := beginScale lookup p dim attention
  have dstA := entry.destination p
  have readX : word a 14 = word v 14 := congrArg (Value.get 64) entry.kept.2.2.2.2.2.1
  obtain ⟨b,n,loop,_,r,frame⟩ := run lookup p zero stop (MxcsrMasked.of_saved entry.kept.2.2.2.2.2.2.2 mx)
    (readX.symm ▸ x) (ptr.symm ▸ weights) (dstA.symm ▸ out)
  rw [dstA] at frame
  have post := entry.trans ⟨r.kept,r.r8,r.r9,r.r10,r.r11,r.xmm3⟩
  have dimB : p.tailDim b n := by
    have sp : word b 4 = word v 4 := congrArg (Value.get 64) post.kept.2.1
    cases p <;> simp only [Phase.tailDim,sp] at dim ⊢
    case ffn => exact (congrArg (Value.get 64) post.kept.2.2.2.1).trans dim
    all_goals
      obtain ⟨rd,wd⟩ := dim
      refine ⟨frame.readable rd,(frame.load rd.1 ?_).trans wd⟩
      intro w hw
      simp only [List.mem_singleton] at hw
      exact hw ▸ apart (by intro h; cases h)
  obtain ⟨w,tail,endRegs⟩ := skip lookup p dimB
  exact ⟨w,n,((init.trans loop).trans tail).mono (by decide),post.trans endRegs,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Scale
