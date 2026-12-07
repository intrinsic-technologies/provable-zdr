import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex
import ProvableZdr.Llama2c.Img.Evals105
import ProvableZdr.Llama2c.Img.Evals106

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer Img.Fn.encode

def emitCount (v : Regs) (m : KernelData) : BitVec 32 :=
  ((memLoad m (word v 14) 32).signExtend 64+1#64).setWidth 32
def emitDest (v : Regs) (m : KernelData) : BitVec 64 :=
  word v 5+((memLoad m (word v 14) 32).signExtend 64 <<< 2)

structure EmitRegs (v w : Regs) (m : KernelData) : Prop where
  count : word w 1=(emitCount v m).setWidth 64
  dest : word w 2=emitDest v m
  held : RegistersKeptBut [0,1,2,19] v w

private theorem pointerTest (v : Regs) (m : KernelData) (s : Frames) (rd : Readable m (word v 14) 4) :
    ∃ w, (block 29 b29 v m s).blockStep Img.image=.next
      (if word v 0=0 then block 39 b39 w m s else block 30 b30 w m s) ∧
      word w 0=word v 0 ∧ EmitRegs v w m := by
  unfold word at rd
  rw [Thread.blockStep_enter encodeFn,b29_eval]
  simp only [rd,↓reduceIte,BitVec.and_self,Refine.testFlags_ZF]
  by_cases zero : word v 0=0
  · have eq : (Value.get 64 v[0]==0)=true := beq_iff_eq.mpr zero
    simp only [eq,zero,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,zero,⟨rfl,rfl,by program_kept_but⟩⟩
  · have eq : (Value.get 64 v[0]==0)=false := beq_eq_false_iff_ne.mpr zero
    simp only [eq,zero,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,⟨rfl,rfl,by program_kept_but⟩⟩

/-- A non-null hit loads its live ID. The minus-one sentinel at the
    second branch is impossible for a member of the sorted vocabulary. -/
private theorem hitTest {v m} (s : Frames) {i : Nat} (bound : i<32000)
    (rd : Readable m (word v 0+8) 4) (id : memLoad m (word v 0+8) 32=BitVec.ofNat 32 i) :
    ∃ w, (block 30 b30 v m s).blockStep Img.image=.next (block 31 b31 w m s) ∧
      word w 0=BitVec.ofNat 64 i ∧ RegistersKeptBut [0,19] v w := by
  have ne : (BitVec.ofNat 32 i==0xffffffff)=false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    have e := congrArg BitVec.toNat h
    change i%(2^32)=4294967295 at e; omega
  unfold word at rd id
  rw [Thread.blockStep_enter encodeFn,b30_eval]
  simp only [rd,id,cmpSpec_ZF,ne,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  refine ⟨_,rfl,?_,by program_kept_but⟩
  change (BitVec.ofNat 32 i).setWidth 64=_
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

/-- The actual bsearch continuation reaches the unrolled fallback only
    when every frozen vocabulary entry differs from the buffered bytes. -/
theorem codepointResult {key v m} (s : Frames) (rd : Readable m (word v 14) 4) (found : Lookup m (word v 0) key) :
    (∃ w, StepsLe Img.image 5 (block 29 b29 v m s) (block 39 b39 w m s) ∧
      EmitRegs v w m ∧ ∀ i<32000, key≠piece i) ∨
    (∃ w i, StepsLe Img.image 8 (block 29 b29 v m s) (block 31 b31 w m s) ∧
      EmitRegs v w m ∧ word w 0=BitVec.ofNat 64 i ∧ i<32000 ∧ key=piece i) := by
  obtain ⟨x,step,ax,args⟩ := pointerTest v m s rd
  rcases found with ⟨zero,absent⟩|⟨nz,read,i,valid,eq,cell⟩
  · rw [ite_eq_left zero] at step
    exact .inl ⟨x,StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide),args,absent⟩
  · rw [ite_eq_right nz] at step
    obtain ⟨w,next,result,kept⟩ := hitTest s valid (ax ▸ read) (ax ▸ cell)
    have path := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 29).length≤5)
    have tail_ := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn next (by decide : max 1 (counts 30).length≤3)
    refine .inr ⟨w,i,path.trans tail_,⟨?_,?_,?_⟩,result,valid,eq⟩
    · exact (congrArg (Value.get 64) (kept.get 1 (by decide) (by decide))).trans args.count
    · exact (congrArg (Value.get 64) (kept.get 2 (by decide) (by decide))).trans args.dest
    · intro j hj
      exact (kept j (by intro h; apply hj; simp_all)).trans (args.held j hj)

end ProvableZdr.Llama2c.BuildTokenizer.Encode
