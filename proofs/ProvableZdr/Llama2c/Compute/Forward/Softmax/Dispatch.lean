import ProvableZdr.Llama2c.Compute.Forward.Softmax.Bounds
import ProvableZdr.Llama2c.Img.Evals83

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Maximum (Live)
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

structure Restored (v w : Regs) (m : KernelData) : Prop where
  bx : word w 3 = (memLoad m (word v 4+80) 32).setWidth 64
  sp : word w 4 = word v 4
  bp : w[5] = v[5]
  width : word w 9 = word v 15
  r12 : w[12] = v[12]
  r13 : w[13] = v[13]
  r14 : w[14] = v[14]
  r15 : w[15] = v[15]
  controls : savedControls w = savedControls v

theorem Restored.after {v a w m} (r : Restored v a m) (l : Live a w) : Restored v w m := by
  obtain ⟨⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩,r9⟩ := l
  exact ⟨(congrArg (Value.get 64) bx).trans r.bx,(congrArg (Value.get 64) sp).trans r.sp,bp.trans r.bp,
    (congrArg (Value.get 64) r9).trans r.width,r12.trans r.r12,r13.trans r.r13,r14.trans r.r14,r15.trans r.r15,
    ctrl.trans r.controls⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

theorem restore {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos) :
    ∃ a, StepsLe img 8 (atBlock 70 (b70 π) v m)
      (if pos<3 then atBlock 163 (b163 π) a m else atBlock 71 (b71 π) a m) ∧ Restored v a m := by
  have flags : ∀ i : Fin 512, ((cmpSpec (BitVec.ofNat 32 i.val) 2).CF || (cmpSpec (BitVec.ofNat 32 i.val) 2).ZF) =
      decide (i.val<3) := by decide +kernel
  have flag := flags ⟨pos,p.bound⟩
  have slot : Readable m (word v 4+76) 4 := (⟨by decide,by decide⟩ : Fits 76 4 168).read p.stack
  have bx : Readable m (word v 4+80) 4 := (⟨by decide,by decide⟩ : Fits 80 4 168).read p.stack
  have position := p.position
  have move : ∃ a, (atBlock 70 (b70 π) v m).blockStep img = .next
      (if pos<3 then atBlock 163 (b163 π) a m else atBlock 71 (b71 π) a m) ∧ Restored v a m := by
    simp only [word] at slot bx position
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b70_eval]
    simp only [slot,bx,position,flag,↓reduceIte]
    by_cases small : pos<3 <;> simp only [small,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?go,?_⟩
      case go => rfl
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,go,r⟩ := move
  exact ⟨a,StepsLe.blockAt lookup go (by decide : max 1 (counts 70).length ≤ 8),r⟩

theorem startSmall {v : Regs} {m : KernelData} :
    ∃ a, StepsLe img 8 (atBlock 163 (b163 π) v m) (atBlock 74 (b74 π) a m) ∧
      word a 0 = 0 ∧ word a 2 = 0 ∧ Live v a := by
  have move : ∃ a, (atBlock 163 (b163 π) v m).blockStep img = .next (atBlock 74 (b74 π) a m) ∧
      word a 0 = 0 ∧ word a 2 = 0 ∧ Live v a := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b163_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_,?_⟩
    case go => rfl
    · rfl
    · rfl
    · exact ⟨by scalar_keep_regs v,rfl⟩
  obtain ⟨a,go,r⟩ := move
  exact ⟨a,StepsLe.blockAt lookup go (by decide : max 1 (counts 163).length ≤ 8),r⟩

theorem startPacked {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos) :
    ∃ a, StepsLe img 12 (atBlock 71 (b71 π) v m) (atBlock 72 (b72 π) a m) ∧
      word a 0 = buf ∧ word a 2 = buf+BitVec.ofNat 64 (16*((pos+1)/4)) ∧ Live v a := by
  have rd : Readable m (word v 4+64) 8 := (⟨by decide,by decide⟩ : Fits 64 8 168).read p.stack
  have count : Readable m (word v 4+160) 8 := (⟨by decide,by decide⟩ : Fits 160 8 168).read p.stack
  have base := p.base
  have bytes := p.bytes
  have move : ∃ a, (atBlock 71 (b71 π) v m).blockStep img = .next (atBlock 72 (b72 π) a m) ∧
      word a 0 = buf ∧ word a 2 = buf+BitVec.ofNat 64 (16*((pos+1)/4)) ∧ Live v a := by
    simp only [word] at rd count base bytes
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b71_eval]
    simp only [rd,count,base,bytes,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_,?_⟩
    case go => rfl
    · rfl
    · rfl
    · exact ⟨by scalar_keep_regs v,rfl⟩
  obtain ⟨a,go,r⟩ := move
  exact ⟨a,StepsLe.blockAt lookup go (by decide : max 1 (counts 71).length ≤ 12),r⟩

theorem endPacked {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos) :
    ∃ a, StepsLe img 20 (atBlock 73 (b73 π) v m)
      (if remainder pos=0 then atBlock 78 (b78 π) a m else atBlock 74 (b74 π) a m) ∧
      word a 0 = BitVec.ofNat 64 (aligned pos) ∧ word a 2 = BitVec.ofNat 64 (aligned pos) ∧ Live v a := by
  have tests : ∀ i : Fin 512, (andFlags (BitVec.ofNat 32 (i.val+1) &&& 3)).ZF.getD false = decide (remainder i.val=0) ∧
      (BitVec.ofNat 32 (i.val+1) &&& 4294967292).setWidth 64 = BitVec.ofNat 64 (aligned i.val) := by decide +kernel
  obtain ⟨flag,index⟩ := tests ⟨pos,p.bound⟩
  have slot : Readable m (word v 4+88) 4 := (⟨by decide,by decide⟩ : Fits 88 4 168).read p.stack
  have count := p.count
  have move : ∃ a, (atBlock 73 (b73 π) v m).blockStep img = .next
      (if remainder pos=0 then atBlock 78 (b78 π) a m else atBlock 74 (b74 π) a m) ∧
      word a 0 = BitVec.ofNat 64 (aligned pos) ∧ word a 2 = BitVec.ofNat 64 (aligned pos) ∧ Live v a := by
    simp only [word] at slot count
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b73_eval]
    simp only [slot,count,flag,↓reduceIte]
    by_cases done_ : remainder pos=0 <;> simp only [done_,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?go,?_,?_,?_⟩
      case go => rfl
      · exact index
      · exact index
      · exact ⟨by scalar_keep_regs v,rfl⟩
  obtain ⟨a,go,rest⟩ := move
  exact ⟨a,StepsLe.blockAt lookup go (by decide : max 1 (counts 73).length ≤ 20),rest⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
