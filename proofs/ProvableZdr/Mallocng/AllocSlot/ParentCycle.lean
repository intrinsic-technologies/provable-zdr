import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Mallocng.AllocSlot.ParentEntry

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

theorem b113_parent (v : Regs) (m : KernelData) (fs : List (Frame KernelData))
    (rd : Readable m (word v 6-4) 1) (check : memLoad m (word v 6-4) 8=0) :
    ∃ w, (blk 113 Fn.alloc_slot.b113 v m fs).blockStep image=.next (blk 115 Fn.alloc_slot.b115 w m fs) ∧
      word w 0=word v 0 ∧ word w 8=word v 8 ∧ word w 9=word v 9 ∧ parentCycle w=parentCycle v := by
  unfold word at rd check
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b113_eval]
  simp only [rd,check,cmpSpec_ZF,beq_self_eq_true,↓reduceIte]
  refine ⟨?_,?jump,?_,?_,?_,?_⟩
  case jump => alloc_slot_jump
  all_goals rfl

theorem b115_parent (v : Regs) (m : KernelData) (fs : List (Frame KernelData)) (i : Nat) (small : i<256)
    (idx : (word v 0).setWidth 32=BitVec.ofNat 32 i) (slack : word v 9=0) :
    ∃ w, (blk 115 Fn.alloc_slot.b115 v m fs).blockStep image=.next
        (if i=0 then blk 120 Fn.alloc_slot.b120 w m fs else blk 116 Fn.alloc_slot.b116 w m fs) ∧
      word w 0=word v 0 ∧ word w 8=word v 8 ∧ word w 9=0 ∧ parentCycle w=parentCycle v := by
  have branch : ∀ d, d<256 → (!(cmpSpec (0:BitVec 64) ((BitVec.ofNat 32 d).signExtend 64)).CF)=decide (d=0) := by decide +kernel
  unfold word at idx slack
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b115_eval]
  simp only [idx,slack,branch i small,decide_eq_true_eq]
  split
  all_goals
    refine ⟨?_,?jump,?_,?_,?_,?_⟩
    case jump => alloc_slot_jump
    all_goals first | rfl | exact slack

theorem b116_parent (v : Regs) (m : KernelData) (fs : List (Frame KernelData))
    (zero : word v 8=0) (slack : word v 9=0) :
    ∃ w, (blk 116 Fn.alloc_slot.b116 v m fs).blockStep image=.next (blk 120 Fn.alloc_slot.b120 w m fs) ∧
      (word w 0).setWidth 32=0 ∧ parentCycle w=parentCycle v := by
  unfold word at zero slack
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b116_eval]
  let a := (0:BitVec 64) >>> 5 ||| (0:BitVec 64)
  let b := a ||| a >>> 2
  have mask : (b ||| b >>> 4).setWidth 32=0 := by unfold b a; decide
  unfold b a at mask
  have az (x : BitVec 32) : x &&& (0:BitVec 32)=(0:BitVec 32) := BitVec.and_zero
  simp only [zero,slack,mask,az,show (!(cmpSpec (0:BitVec 64) ((0:BitVec 32).signExtend 64)).CF)=true from rfl,↓reduceIte]
  refine ⟨?_,?jump,?idx,?cycle⟩
  case jump => alloc_slot_jump
  case idx => rfl
  case cycle => rfl

theorem b120_parent (v : Regs) (m : KernelData) (fs : List (Frame KernelData)) (idx : (word v 0).setWidth 32=0) :
    ∃ w, (blk 120 Fn.alloc_slot.b120 v m fs).blockStep image=.next (blk 122 Fn.alloc_slot.b122 w m fs) ∧
      parentCycle w=parentCycle v := by
  unfold word at idx
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b120_eval]
  simp only [idx,Refine.testFlags_ZF,BitVec.and_self,beq_self_eq_true,↓reduceIte]
  refine ⟨?_,?jump,?_⟩
  case jump => alloc_slot_jump
  all_goals rfl

/-- With zero slack, every candidate byte reaches the unshifted framing
block. A nonzero byte takes the mask path, which yields zero immediately. -/
theorem parent_cycle_run (v : Regs) (m : KernelData) (fs : List (Frame KernelData)) (d : Nat)
    (small : d<256) (raw : (word v 0).setWidth 32=BitVec.ofNat 32 d) (delta : word v 8=0) (slack : word v 9=0)
    (rd : Readable m (word v 6-4) 1) (check : memLoad m (word v 6-4) 8=0) :
    ∃ w, StepsLe image 60 (blk 113 Fn.alloc_slot.b113 v m fs) (blk 122 Fn.alloc_slot.b122 w m fs) ∧
      parentCycle w=parentCycle v := by
  obtain ⟨a,s113,ax,dx,sl,keepA⟩ := b113_parent v m fs rd check
  have ixA := (congrArg (BitVec.setWidth 32) ax).trans raw
  obtain ⟨b,s115,bx,bd,bs,keepB⟩ := b115_parent a m fs d small ixA (sl.trans slack)
  have path := StepsLe.blockAt (n:=8) func_alloc_slot s113 (by decide)
  by_cases no : d=0
  · rw [ite_eq_left no] at s115
    subst d
    change (word a 0).setWidth 32=(0:BitVec 32) at ixA
    obtain ⟨w,s120,keep⟩ := b120_parent b m fs ((congrArg (BitVec.setWidth 32) bx).trans ixA)
    exact ⟨w,((path.trans (StepsLe.blockAt (n:=8) func_alloc_slot s115 (by decide))).trans
      (StepsLe.blockAt (n:=8) func_alloc_slot s120 (by decide))).mono (by decide),keep.trans (keepB.trans keepA)⟩
  · rw [ite_eq_right no] at s115
    obtain ⟨z,s116,zero,keepZ⟩ := b116_parent b m fs (bd.trans (dx.trans delta)) bs
    obtain ⟨w,s120,keep⟩ := b120_parent z m fs zero
    exact ⟨w,(((path.trans (StepsLe.blockAt (n:=8) func_alloc_slot s115 (by decide))).trans
      (StepsLe.blockAt (n:=24) func_alloc_slot s116 (by decide))).trans (StepsLe.blockAt (n:=8) func_alloc_slot s120 (by decide))).mono
        (by decide),keep.trans (keepZ.trans (keepB.trans keepA))⟩

end ProvableZdr.Mallocng.AllocSlot
