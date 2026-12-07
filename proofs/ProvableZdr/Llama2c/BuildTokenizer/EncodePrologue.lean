import ProvableZdr.Llama2c.BuildTokenizer.EncodeSort
import ProvableZdr.Llama2c.BuildTokenizer.BuildAllocate
import ProvableZdr.Llama2c.Img.Evals101

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.encode
set_option maxRecDepth 12000

def setupMem (c : Call) :=
  memStore (StackWords.save c (Build.savedWords c) c.mem) (c.rsp-76) ((word c.args 1).setWidth 32)

theorem setupFrame (c : Call) : KeptBytes c.mem (setupMem c) (StackWords.ranges c (Build.savedWords c)++[(c.rsp-76,4)]) :=
  (StackWords.save_kept c (Build.savedWords c) c.mem).trans (KeptBytes.store _ _ _)

/-- Save the six callee registers and the EOS argument. A real chat prompt
    has a nonnull pointer, selecting the normal entry at block 1. -/
theorem prologue (c : Call) (s : Frames) (words : StackWords.Room 10 c)
    (eos : Writable Img.image.code c.mem (c.rsp-76) 4) (text : word c.args 6≠0) :
    ∃ w, (block 0 b0 c.args c.mem s).blockStep Img.image=.next (block 1 b1 w (setupMem c) s) ∧
      w[4]=⟨64,c.rsp-88⟩ ∧ RegistersKeptBut [4,19] c.args w := by
  have wr (i : Fin 11) (positive : i≠0) : Writable Img.image.code c.mem
      (Value.get 64 c.args[4]-BitVec.ofNat 64 (8*i.val)) 8 := words.write i positive
  change Writable Img.image.code c.mem (Value.get 64 c.args[4]-76) 4 at eos
  have nz : (Value.get 64 c.args[6]==0)=false := beq_eq_false_iff_ne.mpr text
  rw [Thread.blockStep_enter encodeFn,b0_eval]
  dsimp only
  simp only [writable_memStore_iff]
  erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
    ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide)),ite_eq_left eos]
  simp only [BitVec.and_self,Refine.testFlags_ZF,nz,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,
    Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,rfl,by program_kept_but⟩

structure Inputs (v w : Regs) : Prop where
  text : w[3]=⟨64,word v 6⟩
  ids : w[5]=⟨64,word v 8⟩
  object : w[13]=⟨64,word v 7⟩
  count : w[14]=⟨64,word v 9⟩
  bos : w[15]=⟨64,((word v 2).setWidth 32).setWidth 64⟩
  kept : RegistersKeptBut [3,5,13,14,15,19] v w

/-- The cached-index branch depends on the pointer at tokenizer+16. Both
    branches capture the input pointers as lifted 64-bit values. -/
theorem selectIndex (v : Regs) (m : KernelData) (s : Frames) (rd : Readable m (word v 7+16) 8) :
    ∃ w, (block 1 b1 v m s).blockStep Img.image=.next
      (if memLoad m (word v 7+16) 64=0 then block 45 b45 w m s else block 2 b2 w m s) ∧ Inputs v w := by
  unfold word at rd
  rw [Thread.blockStep_enter encodeFn,b1_eval]
  simp only [rd,↓reduceIte,cmpSpec_ZF]
  by_cases z : memLoad m (word v 7+16) 64=0
  · have e : (memLoad m (Value.get 64 v[7]+16) 64==0)=true := beq_iff_eq.mpr z
    simp only [e,↓reduceIte,z,Thread.transfer_jump_local,Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩⟩
  · have e : (memLoad m (Value.get 64 v[7]+16) 64==0)=false := beq_eq_false_iff_ne.mpr z
    simp only [e,Bool.false_eq_true,↓reduceIte,z,Thread.transfer_jump_local,Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
