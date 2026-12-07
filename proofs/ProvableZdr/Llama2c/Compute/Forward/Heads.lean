import ProvableZdr.Llama2c.Compute.Forward.Softmax

namespace ProvableZdr.Llama2c.Compute.Forward.Heads
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000

def model (v : Regs) (m : KernelData) := memLoad m (word v 4+56) 64

structure Input (cm : CodeMap) (v : Regs) (m : KernelData) (i : Nat) : Prop where
  head : i<32
  stack : Readable m (word v 4) 128
  counter : memLoad m (word v 4+72) 32=BitVec.ofNat 32 i
  store : Writable cm m (word v 4+72) 4
  modelApart : Apart m (word v 4+56) 8 (word v 4+72) 4
  readHeads : Readable m (model v m+12) 4
  headCount : memLoad m (model v m+12) 32=32
  countApart : Apart m (model v m+12) 4 (word v 4+72) 4

structure Advanced (v w : Regs) (m : KernelData) (i : Nat) : Prop where
  count : word w 0=BitVec.ofNat 64 (i+1)
  model : word w 7=Heads.model v m
  cursor : word w 14=word v 14+memLoad m (word v 4+120) 64
  r1 : w[1]=v[1]
  r2 : w[2]=v[2]
  bx : w[3]=v[3]
  sp : w[4]=v[4]
  bp : w[5]=v[5]
  r6 : w[6]=v[6]
  r8 : w[8]=v[8]
  r9 : w[9]=v[9]
  r10 : w[10]=v[10]
  r11 : w[11]=v[11]
  r12 : w[12]=v[12]
  r13 : w[13]=v[13]
  r15 : w[15]=v[15]
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

private def more (i : Nat) : Bool :=
  let flags := cmpSpec (32 : BitVec 32) (BitVec.ofNat 32 i+1)
  !(flags.ZF || (flags.SF != flags.OF))

private theorem tests (i : Fin 32) : more i.val=decide (i.val<31) ∧
    (BitVec.ofNat 32 i.val+1).setWidth 64=BitVec.ofNat 64 (i.val+1) := by
  have all : ∀ j : Fin 32, more j.val=decide (j.val<31) ∧
      (BitVec.ofNat 32 j.val+1).setWidth 64=BitVec.ofNat 64 (j.val+1) := by decide +kernel
  exact all i

/-- Increment the head number in the caller frame and advance its data cursor.
    Heads zero through thirty resume the score phase. Head 31 exits attention. -/
theorem advance {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
    {v m i} (p : Input img.code v m i) :
    ∃ w n, StepsLe img 25 (atBlock 97 (b97 π) v m)
      (if i<31 then atBlock 46 (b46 π) w n else atBlock 98 (b98 π) w n) ∧ Advanced v w m i ∧
      memLoad n (word v 4+72) 32=BitVec.ofNat 32 (i+1) ∧ KeptBytes m n [(word v 4+72,4)] := by
  let sp := word v 4
  let next := BitVec.ofNat 32 i+1
  let n := memStore m (sp+72) next
  have frame : KeptBytes m n [(sp+72,4)] := KeptBytes.store ..
  have slot : memLoad n (sp+72) 32 = next := memLoad_memStore_kernel img.code m _ (by decide) (by decide) next p.store
  have mslot : Readable m (sp+56) 8 := (⟨by decide,by decide⟩ : Fits 56 8 128).read p.stack
  have entry : memLoad n (sp+56) 64 = model v m := by
    apply frame.load mslot.1
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact p.modelApart
  have count : memLoad n (model v m+12) 32=32 := by
    refine Eq.trans (frame.load p.readHeads.1 ?_) p.headCount
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact p.countApart
  have rd : Readable m (sp+120) 8 := (⟨by decide,by decide⟩ : Fits 120 8 128).read p.stack
  have changed : Readable n (sp+72) 4 := frame.readable ((⟨by decide,by decide⟩ : Fits 72 4 128).read p.stack)
  have after_ := frame.readable mslot
  have heads := frame.readable p.readHeads
  have wr := p.store
  have old := p.counter
  obtain ⟨flag,index⟩ := tests ⟨i,p.head⟩
  dsimp only [more] at flag
  have move : ∃ w, (atBlock 97 (b97 π) v m).blockStep img = .next
      (if i<31 then atBlock 46 (b46 π) w n else atBlock 98 (b98 π) w n) ∧ Advanced v w m i := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b97_eval]
    simp only [n,next,sp,word] at rd wr old changed after_ heads entry count slot
    simp only [rd,wr,old,changed,after_,entry,heads,count,slot,flag,↓reduceIte]
    by_cases repeat_ : i<31 <;> simp only [repeat_,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?go,?_⟩
      case go => rfl
      exact ⟨index,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,n,StepsLe.blockAt lookup go (by decide : max 1 (counts 97).length ≤ 25),regs,
    slot.trans (by rw [show next=BitVec.ofNat 32 i+1 from rfl,Nat.add_comm i 1,BitVec.ofNat_add,BitVec.add_comm]; rfl),frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Heads
