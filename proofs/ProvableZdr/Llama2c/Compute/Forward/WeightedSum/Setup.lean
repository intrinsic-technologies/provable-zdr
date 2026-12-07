import ProvableZdr.Llama2c.Compute.Forward.WeightedSum
import ProvableZdr.Llama2c.Img.Evals66

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000

def cache (v : Regs) (m : KernelData) := memLoad m (word v 15+256) 64
def firstValue (v : Regs) (m : KernelData) := cache v m + (word v 12 <<< 2)

structure Starts (v w : Regs) (m : KernelData) : Prop where
  kept : Keep v w
  out : word w 1 = word v 0
  values : word w 0 = firstValue v m
  limit : word w 2 = 512
  headBase : word w 8 = memLoad m (word v 4+24) 64
  width : word w 9 = memLoad m (word v 4+8) 64
  cache : word w 11 = cache v m
  df : w[22]=v[22]

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

theorem init {v : Regs} {m} (width : word v 3=128) (stack : Readable m (word v 4) 56)
    (model : Readable m (word v 15+256) 8) (groups : memLoad m (word v 4+44) 32 = 32) :
    ∃ w, StepsLe img 20 (atBlock 79 (b79 π) v m) (atBlock 81 (b81 π) w m) ∧ Starts v w m := by
  have rd : Readable m (word v 4+8) 8 := (⟨by decide,by decide⟩ : Fits 8 8 56).read stack
  have first : ∃ a, (atBlock 79 (b79 π) v m).blockStep img = .next (atBlock 80 (b80 π) a m) ∧
      Keep v a ∧ word a 1=word v 0 ∧ word a 9=memLoad m (word v 4+8) 64 ∧ word a 11=cache v m ∧ a[22]=v[22] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b79_eval]
    simp only [word] at rd model width
    simp only [rd,model,width,↓reduceIte,show
      ((testFlags ((128 : BitVec 64).setWidth 32 &&& (128 : BitVec 64).setWidth 32)).ZF.getD false ||
        (testFlags ((128 : BitVec 64).setWidth 32 &&& (128 : BitVec 64).setWidth 32)).SF.getD false !=
        (testFlags ((128 : BitVec 64).setWidth 32 &&& (128 : BitVec 64).setWidth 32)).OF.getD false) = false by decide,
      Bool.false_eq_true,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_,?_,?_,?_⟩
    case go => rfl
    · exact by scalar_keep_regs v
    all_goals rfl
  obtain ⟨a,go,va,out,sz,base,df⟩ := first
  have sp : word a 4=word v 4 := congrArg (Value.get 64) va.2.1
  have rd44 : Readable m (word a 4+44) 4 := by rw [sp]; exact (⟨by decide,by decide⟩ : Fits 44 4 56).read stack
  have rd24 : Readable m (word a 4+24) 8 := by rw [sp]; exact (⟨by decide,by decide⟩ : Fits 24 8 56).read stack
  have count : memLoad m (word a 4+44) 32=32 := by rw [sp,groups]
  have move : ∃ w, (atBlock 80 (b80 π) a m).blockStep img = .next (atBlock 81 (b81 π) w m) ∧ Starts v w m := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b80_eval]
    simp only [word] at rd44 rd24 count
    simp only [rd44,rd24,count,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨va.trans (by scalar_keep_regs a),out,?_,rfl,?_,sz,base,df⟩
    · change word a 11 + (word a 12 <<< 2) = firstValue v m
      rw [base,show word a 12 = word v 12 from congrArg (Value.get 64) va.2.2.2.1]; rfl
    · change memLoad m (word a 4+24) 64 = _
      rw [sp]
  obtain ⟨w,next,regs⟩ := move
  have before := StepsLe.blockAt lookup go (by decide : max 1 (counts 79).length ≤ 8)
  have after_ := StepsLe.blockAt lookup next (by decide : max 1 (counts 80).length ≤ 12)
  exact ⟨w,before.trans after_,regs⟩

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum
