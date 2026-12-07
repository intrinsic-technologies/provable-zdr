import ProvableZdr.Llama2c.Compute.Forward.VectorLoops
import ProvableZdr.Llama2c.Img.Evals72
import ProvableZdr.Llama2c.Img.Evals79

namespace ProvableZdr.Llama2c.Compute.Forward.Residuals

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

structure Live (v w : Regs) : Prop where
  kept : Keep v w
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]
  divisor : w[26] = v[26]

private theorem Live.trans {u v w} (a : Live u v) (b : Live v w) : Live u w :=
  ⟨a.kept.trans b.kept,b.r8.trans a.r8,b.r9.trans a.r9,b.r10.trans a.r10,b.r11.trans a.r11,b.divisor.trans a.divisor⟩

private theorem Live.vector {p v w} (s : VectorLoops.Stable p v w) : Live v w :=
  ⟨s.kept,s.r8,s.r9,s.r10,s.r11,s.divisor⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem setupAttention {v : Regs} {m} (width : word v 2 = 4096) :
    ∃ w, StepsLe img 8 (atBlock 105 (b105 π) v m) (atBlock 106 (b106 π) w m) ∧
      word w 0 = 0 ∧ word w 2 = 16384 ∧ Live v w := by
  have move : ∃ w, (atBlock 105 (b105 π) v m).blockStep img = .next (atBlock 106 (b106 π) w m) ∧
      word w 0 = 0 ∧ word w 2 = 16384 ∧ Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b105_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_,?_⟩
    case go => rfl
    · rfl
    · change ((BitVec.setWidth 64 ((word v 2).setWidth 32 >>> 2)) <<< 4) = _
      rw [width]; decide
    · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,h⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 105).length ≤ 8),h⟩

private theorem setupFFN {v : Regs} {m} (width : word v 7 = 4096) :
    ∃ w, StepsLe img 8 (atBlock 144 (b144 π) v m) (atBlock 145 (b145 π) w m) ∧
      word w 0 = 0 ∧ word w 2 = 16384 ∧ Live v w := by
  have move : ∃ w, (atBlock 144 (b144 π) v m).blockStep img = .next (atBlock 145 (b145 π) w m) ∧
      word w 0 = 0 ∧ word w 2 = 16384 ∧ Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b144_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_,?_⟩
    case go => rfl
    · rfl
    · change ((BitVec.setWidth 64 ((word v 7).setWidth 32 >>> 2)) <<< 4) = _
      rw [width]; decide
    · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,h⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 144).length ≤ 8),h⟩

private theorem skipAttentionTail {v : Regs} {m} (dim : word v 12 = 4096) :
    ∃ w, StepsLe img 10 (atBlock 107 (b107 π) v m) (atBlock 179 (b179 π) w m) ∧ Live v w := by
  have move : ∃ w, (atBlock 107 (b107 π) v m).blockStep img = .next (atBlock 179 (b179 π) w m) ∧
      Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b107_eval]
    simp only [word] at dim
    have mask : (cmpSpec ((4096 : BitVec 64).setWidth 32 &&& 4294967292)
        ((4096 : BitVec 64).setWidth 32)).ZF = true := by decide
    simp only [dim,mask,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,h⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 107).length ≤ 10),h⟩

private theorem skipFFNTail {v : Regs} {m} (read : Readable m (word v 4 + 92) 4)
    (dim : memLoad m (word v 4 + 92) 32 = 4096) :
    ∃ w, StepsLe img 10 (atBlock 146 (b146 π) v m) (atBlock 151 (b151 π) w m) ∧ Live v w := by
  have move : ∃ w, (atBlock 146 (b146 π) v m).blockStep img = .next (atBlock 151 (b151 π) w m) ∧
      Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b146_eval]
    simp only [word] at read dim
    simp only [read,dim,↓reduceIte]
    simp only [cmpSpec_ZF]
    simp only [show (((4096 : BitVec 32) &&& 4294967292) == 4096) = true by decide,
      ↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,h⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 146).length ≤ 10),h⟩


/-- The release's attention residual adds all 4,096 floats, reaching the branch
    that reloads the FFN normalization pointers. -/
theorem attention {v : Regs} {m} (mx : MxcsrMasked v) (width : word v 2 = 4096)
    (dim : word v 12 = 4096) (src : Readable m (word v 3) 16384)
    (dst : Readable m (word v 14) 16384) (wr : Writable img.code m (word v 14) 16384) :
    ∃ w n, StepsLe img 18450 (atBlock 105 (b105 π) v m) (atBlock 179 (b179 π) w n) ∧
      Live v w ∧ KeptBytes m n [(word v 14,16384)] := by
  obtain ⟨a,setup,first,limit,live⟩ := setupAttention lookup width
  have ptr : word a 3 = word v 3 := congrArg (Value.get 64) live.kept.1
  have out : word a 14 = word v 14 := congrArg (Value.get 64) live.kept.2.2.2.2.2.1
  obtain ⟨b,n,loop,_,stable,frame⟩ := VectorLoops.run lookup .attentionResidual a (cells := 1024)
    (by decide) first limit (MxcsrMasked.of_saved live.kept.2.2.2.2.2.2.2 mx)
    (by change Readable m (word a 3) 16384; rwa [ptr])
    (by change Readable m (word a 14) 16384; rwa [out])
    (by change Writable img.code m (word a 14) 16384; rwa [out])
  have total := live.trans (Live.vector stable)
  have size : word b 12 = 4096 := (congrArg (Value.get 64) total.kept.2.2.2.1).trans dim
  obtain ⟨c,skip,last⟩ := skipAttentionTail lookup size
  change KeptBytes m n [(word a 14,16384)] at frame
  exact ⟨c,n,((setup.trans loop).trans skip).mono (by decide),total.trans last,out ▸ frame⟩

/-- The FFN residual reaches the layer counter. The saved model width is read
    after the stores and remains available because the stack word is apart from x. -/
theorem ffn {v : Regs} {m} (mx : MxcsrMasked v) (width : word v 7 = 4096)
    (src : Readable m (word v 3) 16384) (dst : Readable m (word v 14) 16384)
    (wr : Writable img.code m (word v 14) 16384) (read : Readable m (word v 4+92) 4)
    (dim : memLoad m (word v 4+92) 32 = 4096) (apart : Apart m (word v 4+92) 4 (word v 14) 16384) :
    ∃ w n, StepsLe img 18450 (atBlock 144 (b144 π) v m) (atBlock 151 (b151 π) w n) ∧
      Live v w ∧ KeptBytes m n [(word v 14,16384)] := by
  obtain ⟨a,setup,first,limit,live⟩ := setupFFN lookup width
  have ptr : word a 3 = word v 3 := congrArg (Value.get 64) live.kept.1
  have out : word a 14 = word v 14 := congrArg (Value.get 64) live.kept.2.2.2.2.2.1
  obtain ⟨b,n,loop,_,stable,frame⟩ := VectorLoops.run lookup .ffnResidual a (cells := 1024)
    (by decide) first limit (MxcsrMasked.of_saved live.kept.2.2.2.2.2.2.2 mx)
    (by change Readable m (word a 3) 16384; rwa [ptr])
    (by change Readable m (word a 14) 16384; rwa [out])
    (by change Writable img.code m (word a 14) 16384; rwa [out])
  change KeptBytes m n [(word a 14,16384)] at frame
  rw [out] at frame
  have total := live.trans (Live.vector stable)
  have sp : word b 4 = word v 4 := congrArg (Value.get 64) total.kept.2.1
  have saved : memLoad n (word v 4+92) 32 = 4096 :=
    (frame.load read.1 (by intro w hw; simp only [List.mem_singleton] at hw; exact hw ▸ apart)).trans dim
  obtain ⟨c,skip,last⟩ := skipFFNTail lookup (sp.symm ▸ frame.readable read) (sp.symm ▸ saved)
  exact ⟨c,n,((setup.trans loop).trans skip).mono (by decide),total.trans last,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Residuals
