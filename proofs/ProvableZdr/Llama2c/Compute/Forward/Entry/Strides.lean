import ProvableZdr.Llama2c.Compute.Forward.Entry.Position

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def stridePrefix (pos : Nat) : List Slot :=
  [⟨48,64,16384⟩,⟨120,64,128⟩,⟨240,64,512⟩,⟨152,64,BitVec.ofNat 64 (4*pos)⟩]
def strideSlots (pos : Nat) := stridePrefix pos ++ [⟨248,64,44032⟩]

/-- Set the attention byte strides and the 44,032-byte hidden-vector extent,
    taking the positive-dimension branch for all launch positions. -/
theorem strides {c v m pos} (r : PositionRegs c v pos) (stack : Musl.Fmt.Region m (sp c) 368)
    (hidden : memLoad m (sp c+272) 32=11008) (release : pos<512) :
    ∃ w, StepsLe Img.image 15 (atBlock 5 (b5 π) v m) (atBlock 6 (b6 π) w (Slot.record (sp c) m (strideSlots pos))) ∧
      PositionRegs c w pos ∧ KeptBytes m (Slot.record (sp c) m (strideSlots pos)) ((strideSlots pos).map (Slot.range (sp c))) := by
  have atPos : cbwSpec 64 ((BitVec.ofNat 64 pos).setWidth 32) <<< 2=BitVec.ofNat 64 (4*pos) := by
    change (((BitVec.ofNat 64 pos).setWidth 32).signExtend 64 <<< 2)=_
    rw [BitVec.setWidth_ofNat_of_le (by decide : 32≤64),Matmul.signExtendIndex (by omega),BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul,Nat.mul_comm]
  have w48 : Writable Img.code m (sp c+48) 8 := stack.writeAt 48 8 (by decide) (by decide)
  have w120 : Writable Img.code m (sp c+120) 8 := stack.writeAt 120 8 (by decide) (by decide)
  have w240 : Writable Img.code m (sp c+240) 8 := stack.writeAt 240 8 (by decide) (by decide)
  have w152 : Writable Img.code m (sp c+152) 8 := stack.writeAt 152 8 (by decide) (by decide)
  have w248 : Writable Img.code m (sp c+248) 8 := stack.writeAt 248 8 (by decide) (by decide)
  have rd : Readable m (sp c+272) 4 := stack.readAt 272 4 (by decide) (by decide)
  have read : memLoad (memStore (memStore (memStore (memStore m (sp c+48) (16384 : BitVec 64))
      (sp c+120) (128 : BitVec 64)) (sp c+240) (512 : BitVec 64)) (sp c+152) (BitVec.ofNat 64 (4*pos))) (sp c+272) 32=11008 := by
    have kept := Slot.load stack (⟨by decide,by decide⟩ : Fits 272 4 368) (bits:=32) (stridePrefix pos) (by
      intro s hs; simp only [stridePrefix,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with h|h|h|h <;> subst s <;> simp [Slot.Valid])
    simp only [Slot.record,Slot.save,stridePrefix,List.foldl_cons,List.foldl_nil,BitVec.ofNat_eq_ofNat] at kept
    exact kept.trans hidden
  have sp0 := r.sp
  have hd := r.width
  have posW := r.position
  have dim := r.dim
  have kv := r.stride
  have go : ∃ w, (atBlock 5 (b5 π) v m).blockStep Img.image=.next (atBlock 6 (b6 π) w (Slot.record (sp c) m (strideSlots pos))) ∧
      PositionRegs c w pos := by
    simp only [word] at sp0 hd posW dim kv
    unfold atBlock; rw [Thread.blockStep_enter lookup,b5_eval]
    simp only [sp0,hd,posW,dim,kv,atPos,show (4096 : BitVec 64) <<< 2=16384 by decide,
      show ((128 : BitVec 64).setWidth 32).signExtend 64=128 by decide,show (128 : BitVec 64) <<< 2=512 by decide,
      show (11008 : BitVec 32).signExtend 64 <<< 2=44032 by decide,read,show Img.image.code=Img.code by rfl,
      readable_memStore_iff,writable_memStore_iff,w48,w120,w240,w152,w248,rd,↓reduceIte]
    change ∃ w, Thread.transfer Img.image _ _ _ (.jump _)=_ ∧ PositionRegs c w pos
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Slot.record,strideSlots,stridePrefix,Slot.save,
      List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.sp,r.dim,r.out,r.stride,r.model,r.bound,r.width,r.weights,r.position,r.x,r.df,r.controls⟩
  obtain ⟨w,step,live⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),live,Slot.frame ..⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
