import ProvableZdr.Llama2c.RunState.Frame
import ProvableZdr.Llama2c.Img.Evals13

namespace ProvableZdr.Llama2c.RunState.Guard
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state
set_option maxRecDepth 16000

def finalStore (v : Regs) (m : KernelData) := memStore m (word v 3+120) (word v 0)
def al (v : Regs) := (word v 0).setWidth 8

private theorem flagZero (x : BitVec 64) :
    ((if (x == 0) = true then 1 else 0 : BitVec 8)=0) ↔ x≠0 := by
  by_cases h : x=0 <;> simp [h]

private theorem boolZero (x : Bool) : ((if x=true then 1 else 0 : BitVec 8)=0) ↔ x=false := by cases x <;> decide

private theorem testZero {n : Nat} (x : BitVec n) : (testFlags x).ZF.getD false = (x == 0) := rfl

private theorem orZero (a b : BitVec 8) : a ||| b = 0 ↔ a=0 ∧ b=0 := BitVec.or_eq_zero_iff

local macro "low_byte" : tactic => `(tactic|
  simp only [BitVec.and_self,testZero,cmpSpec_ZF,BitVec.setWidth_setWidth_of_le _ (by decide : 8≤64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8≤32),BitVec.setWidth_or,setWidth_mergeGPR8,
    orZero,flagZero,boolZero,beq_eq_false_iff_ne])

structure First (v w : Regs) (m : KernelData) : Prop where
  byte : al w=0 ↔ memLoad m (word v 4+48) 64≠0 ∧ memLoad m (word v 4+56) 64≠0
  third : w[19].truth = (memLoad m (word v 4+40) 64 == 0)
  hb : word w 2 = memLoad (finalStore v m) (word v 4+32) 64
  q : word w 11 = memLoad (finalStore v m) (word v 4+24) 64
  k : word w 10 = memLoad (finalStore v m) (word v 4+16) 64
  last : word w 6 = word v 0
  kept : RegistersKeptBut [0,1,2,6,7,8,9,10,11,19] v w

theorem first (v : Regs) (m : KernelData) (s : Frames)
    (wr : Writable Img.image.code m (word v 3+120) 8)
    (rd : ∀ k∈[16,24,32,40,48,56], Readable m (word v 4+BitVec.ofNat 64 k) 8) :
    ∃ w, (block 17 (b17 π) v m s).blockStep Img.image=.next (block 18 (b18 π) w (finalStore v m) s) ∧ First v w m := by
  unfold block; rw [Thread.blockStep_enter lookup,b17_eval]; dsimp only
  simp only [readable_memStore_iff]
  erw [ite_eq_left (rd 48 (by decide)),ite_eq_left (rd 56 (by decide)),ite_eq_left (rd 40 (by decide)),ite_eq_left wr,
    ite_eq_left (rd 32 (by decide)),ite_eq_left (rd 24 (by decide)),ite_eq_left (rd 16 (by decide)),
    Thread.transfer_jump_local,Thread.enter_of_func lookup]
  refine ⟨_,rfl,⟨?_,?_,rfl,rfl,rfl,rfl,by program_kept_but⟩⟩
  · change ((_ ||| _ : BitVec 32).setWidth 64).setWidth 8 = 0 ↔ _
    low_byte
    exact Iff.rfl
  · change (Value.ofBool _).truth=_
    simp only [Value.truth_ofBool,BitVec.and_self,testZero,word]

def middleOK (v : Regs) : Prop :=
  ((((al v=0 ∧ v[19].truth=false) ∧ word v 2≠0) ∧ word v 15≠0) ∧ word v 11≠0) ∧ word v 10≠0

theorem middle (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, (block 18 (b18 π) v m s).blockStep Img.image=.next (block 19 (b19 π) w m s) ∧
      (al w=0 ↔ middleOK v) ∧ RegistersKeptBut [0,1,2] v w := by
  unfold block
  rw [Thread.blockStep_enter lookup,b18_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
  refine ⟨_,rfl,?_,by program_kept_but⟩
  change ((_ ||| _ : BitVec 32).setWidth 64).setWidth 8 = 0 ↔ _
  unfold middleOK al word
  low_byte

def beforeLastOK (v : Regs) (m : KernelData) : Prop :=
  (((al v=0 ∧ word v 14≠0) ∧ word v 13≠0) ∧ memLoad m (word v 4) 64≠0) ∧ word v 12≠0

instance (v : Regs) (m : KernelData) : Decidable (beforeLastOK v m) := by
  unfold beforeLastOK; infer_instance

private theorem orFlag (x : BitVec 8) : (orFlags x).ZF.getD false = (x == 0) := rfl

theorem beforeLast (v : Regs) (m : KernelData) (s : Frames) (rd : Readable m (word v 4) 8) :
    ∃ w, (block 19 (b19 π) v m s).blockStep Img.image =
      .next (if beforeLastOK v m then block 20 (b20 π) w m s else block 22 (b22 π) w m s) ∧
      RegistersKeptBut [0,2,19] v w := by
  classical
  change Readable m (Value.get 64 v[4]) 8 at rd
  unfold block; rw [Thread.blockStep_enter lookup,b19_eval,ite_eq_left rd]
  by_cases good : beforeLastOK v m
  all_goals simp only [good,↓reduceIte]
  all_goals unfold beforeLastOK al word at good
  all_goals simp only [orFlag,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,BitVec.and_self,testZero,cmpSpec_ZF,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8≤32),BitVec.setWidth_or,setWidth_mergeGPR8,
    orZero,flagZero,good,not_true_eq_false,not_false_eq_true,and_self,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
  all_goals exact ⟨_,rfl,by program_kept_but⟩

theorem last (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, (block 20 (b20 π) v m s).blockStep Img.image =
      .next (if word v 6=0 then block 22 (b22 π) w m s else block 21 (b21 π) w m s) ∧
      RegistersKeptBut [19] v w := by
  unfold block; rw [Thread.blockStep_enter lookup,b20_eval]
  simp only [BitVec.and_self,testZero,beq_iff_eq,word]
  by_cases zero : Value.get 64 v[6]=0 <;> simp only [zero,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    <;> exact ⟨_,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.RunState.Guard
