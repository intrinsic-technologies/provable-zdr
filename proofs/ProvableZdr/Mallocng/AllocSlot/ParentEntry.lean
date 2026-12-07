import ProvableZdr.Mallocng.AllocSlot.ParentGeometry
import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Llama2c.Img.Evals189
import ProvableZdr.Llama2c.Img.Evals190

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word savedControls)
set_option maxRecDepth 8192

/-- Observations carried unchanged across the parent-slot offset calculation. -/
structure ParentLive where
  idx : BitVec 64
  count2 : BitVec 64
  count3 : BitVec 64
  rsp : BitVec 64
  child : BitVec 64
  parent : BitVec 64
  sc12 : BitVec 64
  stride13 : BitVec 64
  sc14 : BitVec 64
  ctx : BitVec 64
  df : Value
  control : BitVec 64 × BitVec 10

def parentLive (v : Regs) : ParentLive :=
  ⟨word v 1,word v 2,word v 3,word v 4,word v 5,word v 7,word v 12,word v 13,word v 14,word v 15,v[22],savedControls v⟩

structure ParentCycle where
  live : ParentLive
  ptr : BitVec 64
  stop : BitVec 64

def parentCycle (v : Regs) : ParentCycle := ⟨parentLive v,word v 6,word v 10⟩

/-- Compute the slot start and end at block 111. The saved full parent
capacity makes both slack registers zero, even when a previous offset is present. -/
theorem b111_parent {p : Meta} (v : Regs) (m : KernelData) (fs : List (Frame KernelData)) (i : Nat)
    (idx : i<32) (stride : 4≤p.stride)
    (str : word v 0=BitVec.ofNat 64 p.stride) (req : word v 6=BitVec.ofNat 64 (p.stride-4))
    (index : (word v 1).setWidth 32=BitVec.ofNat 32 i)
    (backR : Readable m (word v 7+16) 8) (back : memLoad m (word v 7+16) 64=p.group)
    (rd : Readable m (p.slotStart i-3) 1) :
    let start := p.slotStart i
    ∃ w, (blk 111 Fn.alloc_slot.b111 v m fs).blockStep image=.next
      (if memLoad m (start-3) 8=0 then blk 119 Fn.alloc_slot.b119 w m fs else blk 112 Fn.alloc_slot.b112 w m fs) ∧
      parentLive w=parentLive v ∧ word w 6=start ∧ word w 8=0 ∧ word w 9=0 ∧ word w 10=HeapState.slotEnd p i := by
  intro start
  change Readable m (start-3) 1 at rd
  have sext : (BitVec.ofNat 32 i).signExtend 64=BitVec.ofNat 64 i :=
    (show ∀ k,k<32 → cbwSpec 64 (BitVec.ofNat 32 k)=BitVec.ofNat 64 k by decide) i idx
  have sub : BitVec.ofNat 64 p.stride-4=BitVec.ofNat 64 (p.stride-4) :=
    BitVec.ofNat_sub_ofNat_of_le _ 4 (by decide) stride
  have delta : BitVec.ofNat 64 p.stride-BitVec.ofNat 64 (p.stride-4)-4=0 := by rw [←sub]; bv_omega
  have base : p.group+(BitVec.ofNat 64 i*BitVec.ofNat 64 p.stride)+16=start := by
    unfold start Meta.slotStart Meta.storage
    rw [← BitVec.ofNat_mul,Nat.mul_comm i]; bv_omega
  have tag : p.group+(BitVec.ofNat 64 i*BitVec.ofNat 64 p.stride)+13=start-3 := by rw [←base]; bv_omega
  have asEnd : start+BitVec.ofNat 64 p.stride-4=HeapState.slotEnd p i := by
    unfold HeapState.slotEnd
    rw [←sub]; unfold start; bv_omega
  unfold word at str req index backR back
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b111_eval]
  simp only [backR,back,str,req,index,sext,base,tag,delta,rd,cmpSpec_ZF,beq_iff_eq,↓reduceIte]
  split
  all_goals
    refine ⟨?_,?jump,?live,?ptr,?d,?slack,?stop⟩
    case jump => alloc_slot_jump
    case live => rfl
    case ptr => rfl
    case d => rfl
    case slack => rfl
    case stop => exact asEnd

theorem b112_parent (v : Regs) (m : KernelData) (fs : List (Frame KernelData))
    (rd : Readable m (word v 6-2) 2) :
    ∃ w, (blk 112 Fn.alloc_slot.b112 v m fs).blockStep image=.next (blk 113 Fn.alloc_slot.b113 w m fs) ∧
      (word w 0).setWidth 32=BitVec.ofNat 32 (((memLoad m (word v 6-2) 16).setWidth 32+1).setWidth 8).toNat ∧
      word w 8=word v 8 ∧ word w 9=word v 9 ∧ parentCycle w=parentCycle v := by
  unfold word at rd
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b112_eval]
  simp only [rd,↓reduceIte]
  refine ⟨?_,?jump,?val,?eight,?nine,?cycle⟩
  case jump => alloc_slot_jump
  case eight => rfl
  case nine => rfl
  case cycle => rfl
  case val =>
    let b := ((memLoad m (Value.get 64 v[6]-2) 16).setWidth 32+1).setWidth 8
    change (b.setWidth 64).setWidth 32=BitVec.ofNat 32 b.toNat
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega

theorem b119_parent (v : Regs) (m : KernelData) (fs : List (Frame KernelData)) (rd : Readable m (ctxAddr+12) 1) :
    ∃ w, (blk 119 Fn.alloc_slot.b119 v m fs).blockStep image=.next (blk 113 Fn.alloc_slot.b113 w m fs) ∧
      (word w 0).setWidth 32=BitVec.ofNat 32 (memLoad m (ctxAddr+12) 8).toNat ∧
      word w 8=word v 8 ∧ word w 9=word v 9 ∧ parentCycle w=parentCycle v := by
  have addr : place_alloc_slot.pc Fn.alloc_slot.code 530+7+BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 16)=ctxAddr+12 := by decide +kernel
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b119_eval]
  simp only [addr,rd,↓reduceIte]
  refine ⟨?_,?jump,?val,?eight,?nine,?cycle⟩
  case jump => alloc_slot_jump
  case eight => rfl
  case nine => rfl
  case cycle => rfl
  case val =>
    change ((memLoad m (ctxAddr+12) 8).setWidth 64).setWidth 32=_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega

end ProvableZdr.Mallocng.AllocSlot
