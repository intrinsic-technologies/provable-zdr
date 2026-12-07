import ProvableZdr.Llama2c.Compute.Forward.Entry.Strides
import ProvableZdr.Llama2c.Compute.Forward.Rope.Controls
import ProvableZdr.Llama2c.Img.Evals49

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000

def firstSlots (c : Call) : List Slot := [⟨176,64,0⟩,⟨112,64,model c+176⟩,⟨44,32,0⟩,⟨224,64,model c+192⟩]

structure ScanRegs (c : Call) (v : Regs) (pos : Nat) : Prop extends PositionRegs c v pos where
  index : word v 8=0
  displacement : word v 10=0
  divisor : (Value.get 128 v[26]).setWidth 32=0x45800000

/-- Initialize layer zero and the two quantizer descriptors. The exact
    binary32 divisor is 4,096.0 under the launch MXCSR control bits. -/
theorem firstScan {c v m pos} (r : PositionRegs c v pos) (stack : Musl.Fmt.Region m (sp c) 368)
    (ctrl : mxcsrControlBits (Value.get 32 v[39])=mxcsrControlBits 0x1f80) :
    ∃ w, StepsLe Img.image 12 (atBlock 6 (b6 π) v m) (atBlock 7 (b7 π) w (Slot.record (sp c) m (firstSlots c))) ∧
      ScanRegs c w pos ∧ KeptBytes m (Slot.record (sp c) m (firstSlots c)) ((firstSlots c).map (Slot.range (sp c))) := by
  have w176 : Writable Img.code m (sp c+176) 8 := stack.writeAt 176 8 (by decide) (by decide)
  have w112 : Writable Img.code m (sp c+112) 8 := stack.writeAt 112 8 (by decide) (by decide)
  have w44 : Writable Img.code m (sp c+44) 4 := stack.writeAt 44 4 (by decide) (by decide)
  have w224 : Writable Img.code m (sp c+224) 8 := stack.writeAt 224 8 (by decide) (by decide)
  have coef : (cvtsi2sSpec 32 32 (Value.get 32 v[39]) 0 (4096 : BitVec 32)).setWidth 32=0x45800000 := by
    unfold cvtsi2sSpec; rw [Rope.intControl ctrl]; decide +kernel
  have sp0 := r.sp
  have mod := r.model
  have sz := r.dim
  have lim := r.bound
  have mask := Rope.maskedControl ctrl
  have go : ∃ w, (atBlock 6 (b6 π) v m).blockStep Img.image=.next (atBlock 7 (b7 π) w (Slot.record (sp c) m (firstSlots c))) ∧
      ScanRegs c w pos := by
    simp only [word] at sp0 mod sz lim
    unfold atBlock; rw [Thread.blockStep_enter lookup,b6_eval]
    simp only [sp0,mod,sz,lim,show (4096 : BitVec 64).setWidth 32=4096 by decide,mask,
      show ((cmpSpec ((4095 : BitVec 64).setWidth 32) 2).CF || (cmpSpec ((4095 : BitVec 64).setWidth 32) 2).ZF)=false by decide,
      Bool.false_eq_true,show Img.image.code=Img.code by rfl,writable_memStore_iff,w176,w112,w44,w224,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Slot.record,firstSlots,Slot.save,List.foldl_cons,List.foldl_nil]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.dim,r.out,r.stride,r.model,r.bound,r.width,r.weights,r.position,r.x,r.df,
      (by scalar_controls v : savedControls _=savedControls v).trans r.controls⟩,rfl,rfl,coef⟩
  obtain ⟨w,step,live⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),live,Slot.frame ..⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
