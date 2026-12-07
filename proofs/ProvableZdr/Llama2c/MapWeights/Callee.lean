import ProvableZdr.Llama2c.MapWeights.MallocSites

/-! # Callee-saved registers at the ten malloc calls

Each calling block computes some callee-saved registers that its continuation reads after
the allocator returns. `CalleeAt a v m w` records RBX, RBP, R13, R14 and R15 of the actual
call arguments `w` from the calling block's input registers `v` and store `m`. -/

namespace ProvableZdr.Llama2c.MapWeights.Allocation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 16000

def rbxOf (a : Allocation) (v : Regs) : BitVec 64 := match a with
  | .descriptor .tokens => word v 7+cbwSpec 64 ((word v 0).setWidth 32) <<< 2+cbwSpec 64 ((word v 0).setWidth 32) <<< 2+
      ((word v 6).setWidth 32).signExtend 64 <<< 2
  | .descriptor .query => ((word v 15).setWidth 32).signExtend 64 <<< 4
  | _ => word v 3

def rbpOf (a : Allocation) (v : Regs) (m : KernelData) : BitVec 64 := match a with
  | .descriptor .down => memLoad m (word v 4+8) 64*word v 14
  | _ => word v 5

def r14Of (a : Allocation) (v : Regs) (m : KernelData) : BitVec 64 := match a with
  | .descriptor .tokens =>
    ((word v 6).setWidth 32*memLoad (memStore m (word v 12+24) (word v 7+cbwSpec 64 ((word v 0).setWidth 32) <<< 2))
      (word v 1+20) 32).setWidth 64
  | .embedding => word v 8+cbwSpec 64 (idivResult (cwdSpec ((word v 0).setWidth 32)++(word v 0).setWidth 32)
      ((word v 5).setWidth 32)).fst <<< 2
  | .descriptor .key => word v 14+word v 8+((word v 15-1).setWidth 32).setWidth 64*word v 8
  | .descriptor .value => word v 14+word v 9+memLoad m (word v 4+8) 64*word v 9
  | .descriptor .attentionOut => word v 14+word v 9+word v 10
  | .descriptor .gate => word v 14+word v 8
  | _ => word v 14

def r15Of (a : Allocation) (v : Regs) (m : KernelData) : BitVec 64 := match a with
  | .descriptor .key =>
    (memLoad m (word v 4+16) 32*memLoad (prepared (.descriptor .key) v m)
      (memLoad (prepared (.descriptor .key) v m) (word v 4+24) 64+16) 32*
      memLoad (prepared (.descriptor .key) v m) (word v 4) 32).setWidth 64
  | .descriptor .gate =>
    (memLoad (memStore m (word v 12+56) (word v 9)) (word v 4) 32*
      memLoad (memStore m (word v 12+56) (word v 9)) (memLoad m (word v 4+24) 64+4) 32).setWidth 64
  | _ => word v 15

structure CalleeAt (a : Allocation) (v : Regs) (m : KernelData) (w : Regs) : Prop where
  rbx : word w 3=rbxOf a v
  rbp : word w 5=rbpOf a v m
  r13 : word w 13=word v 13
  r14 : word w 14=r14Of a v m
  r15 : word w 15=r15Of a v m

/-- `mallocEntry` with the callee-saved registers of the actual call. -/
theorem mallocEntryAt {a v m} (room : Room a v m) (s : Frames) :
    ∃ w, (block a.callLabel a.callBody v m s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "malloc" w (a.pushed v m) (a.frames s)) ∧ Args a v w ∧ CalleeAt a v m w := by
  cases a
  case' descriptor f => cases f
  all_goals
    simp only [Room,prepared,word] at room
    simp only [callLabel,callBody,block,Thread.blockStep_enter lookup]
    first | rw [b2_eval] | rw [b4_eval] | rw [b8_eval] | rw [b12_eval] | rw [b15_eval] | rw [b18_eval] | rw [b21_eval] | rw [b24_eval] | rw [b27_eval] | rw [b33_eval]
    dsimp only
    try simp only [writable_memStore_iff,readable_memStore_iff]
    simp only [room,ite_true,Thread.transfer_call_fn]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

end ProvableZdr.Llama2c.MapWeights.Allocation
