import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex
import ProvableZdr.Llama2c.Img.Evals106

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode

def continuation (b : BitVec 8) : Bool := (b.setWidth 32 &&& 192#32)==128

def scratchByte (v : Regs) (m : KernelData) :=
  memStore m (word v 2) ((word v 0).setWidth 8)

def scratchTerminated (v : Regs) (m : KernelData) :=
  memStore (scratchByte v m) (word v 12+word v 15) (0#8)

structure AppendRoom (v : Regs) (m : KernelData) : Prop where
  byte : Writable Img.image.code m (word v 2) 1
  next : Readable m (word v 3+1) 1
  apart : Apart m (word v 3+1) 1 (word v 2) 1
  terminator : Writable Img.image.code m (word v 12+word v 15) 1

/-- Append AL to the scratch string and install its terminator. The input
    byte examined between the stores is the original byte after the cursor. -/
theorem appendByte (v : Regs) (m : KernelData) (s : Frames) (r : AppendRoom v m) :
    let ahead := memLoad m (word v 3+1) 8
    ∃ w, (block 35 b35 v m s).blockStep Img.image=.next
      (if continuation ahead then block 36 b36 w (scratchTerminated v m) s else block 28 b28 w (scratchTerminated v m) s) ∧
      word w 0=ahead.setWidth 64 ∧ RegistersKeptBut [0,2,19] v w := by
  dsimp only
  obtain ⟨wr,rd,away,term⟩ := r
  have fr := KeptBytes.store m (word v 2) ((word v 0).setWidth 8)
  have peek := fr.load (n:=8) rd.1 (fun x hx => (List.mem_singleton.mp hx) ▸ away)
  unfold word at wr rd term peek
  rw [Thread.blockStep_enter encodeFn,b35_eval]
  simp only [wr,readable_memStore_iff,rd,writable_memStore_iff,term,peek,↓reduceIte,cmpSpec_ZF]
  split
  · rename_i h
    change (!continuation (memLoad m (word v 3+1) 8))=true at h
    have no : continuation (memLoad m (word v 3+1) 8)=false := by simpa only [Bool.not_eq_true'] using h
    simp only [no,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  · rename_i h
    change ¬(!continuation (memLoad m (word v 3+1) 8))=true at h
    have yes : continuation (memLoad m (word v 3+1) 8)=true := by simpa using h
    simp only [yes,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,by program_kept_but⟩

/-- CL records whether another continuation may fit. A group of four
    bytes is looked up even if the following byte is also a continuation. -/
theorem lengthGate (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, (block 36 b36 v m s).blockStep Img.image=.next
      (if (word v 1).setWidth 8=0 then block 28 b28 w m s else block 37 b37 w m s) ∧
      RegistersKeptBut [19] v w := by
  rw [Thread.blockStep_enter encodeFn,b36_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,word]
  split <;> simp_all only [↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;>
    exact ⟨_,rfl,by program_kept_but⟩

theorem extendGroup (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, StepsLe Img.image 6 (block 37 b37 v m s) (block 35 b35 w m s) ∧
      word w 3=word v 3+1 ∧ word w 15=word v 15+1 ∧ word w 2=word v 12+word v 15 ∧
      (word w 1).setWidth 8=(if word v 15+1=4 then 0 else 1) ∧ RegistersKeptBut [1,2,3,15,19] v w := by
  have adv : ∃ x, (block 37 b37 v m s).blockStep Img.image=.next (block 38 b38 x m s) ∧
      word x 3=word v 3+1 ∧ RegistersKeptBut [3] v x := by
    rw [Thread.blockStep_enter encodeFn,b37_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  obtain ⟨x,step,cur,held⟩ := adv
  have more : ∃ w, (block 38 b38 x m s).blockStep Img.image=.next (block 35 b35 w m s) ∧
      word w 15=word x 15+1 ∧ word w 2=word x 12+word x 15 ∧
      (word w 1).setWidth 8=(if word x 15+1=4 then 0 else 1) ∧ RegistersKeptBut [1,2,15,19] x w := by
    rw [Thread.blockStep_enter encodeFn,b38_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    refine ⟨_,rfl,rfl,rfl,?_,by program_kept_but⟩
    change (mergeGPR 8 _ _).setWidth 8=_
    rw [setWidth_mergeGPR8,cmpSpec_ZF]
    change (if (!(word x 15+1 == 4#64)) then (1#8) else 0)=(if word x 15+1=4 then 0 else 1)
    simp
  obtain ⟨w,last,n,dst,flag,kept⟩ := more
  have r12 := congrArg (Value.get 64) (held.get 12 (by decide) (by decide))
  have r15 := congrArg (Value.get 64) (held.get 15 (by decide) (by decide))
  change word x 12=word v 12 at r12
  change word x 15=word v 15 at r15
  refine ⟨w,(StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 37).length≤1)).trans
    (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn last (by decide : max 1 (counts 38).length≤5)),
    (congrArg (Value.get 64) (kept.get 3 (by decide) (by decide))).trans cur,r15 ▸ n,r12 ▸ r15 ▸ dst,r15 ▸ flag,?_⟩
  intro i hi
  exact (kept i (by intro h; apply hi; simp_all)).trans (held i (by intro h; apply hi; simp_all))

end ProvableZdr.Llama2c.BuildTokenizer.Encode
