import ProvableZdr.Llama2c.Compute.Forward.Entry.LayerBranch
import ProvableZdr.Llama2c.Img.Evals48

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def posSlots (pos : Nat) : List Slot :=
  [⟨40,32,127⟩,⟨88,32,BitVec.ofNat 32 (pos+1)⟩,⟨232,64,BitVec.ofNat 64 (pos*4096)⟩]

structure PositionRegs (c : Call) (w : Regs) (pos : Nat) : Prop where
  sp : word w 4=Entry.sp c
  dim : word w 2=4096
  out : word w 3=memLoad c.mem (model c+144) 64
  stride : word w 5=4096
  model : word w 7=Entry.model c
  bound : word w 9=4095
  width : word w 11=128
  weights : word w 12=memLoad c.mem (Entry.model c+48) 64
  position : word w 13=BitVec.ofNat 64 pos
  x : word w 14=Entry.x c
  df : w[22]=c.args[22]
  controls : savedControls w=savedControls c.args

theorem Ready.modelSave {c v m pos tok} (r : Ready c v m pos tok) (slots : List Slot)
    (room : ∀ s∈slots, Fits s.off (s.bits/8) 368) (i bits : Nat) (fit : Fits i (bits/8) 264) :
    memLoad (Slot.record (Entry.sp c) m slots) (Entry.model c+BitVec.ofNat 64 i) bits=memLoad c.mem (Entry.model c+BitVec.ofNat 64 i) bits := by
  apply Eq.trans _ (r.fields i bits fit)
  have end_ := fit.ending
  have positive := fit.positive
  have addr := toNat_add_ofNat r.model.1 (by omega : i<264)
  exact Slot.outside r.stack (fit.read r.model) ((r.modelStack.symm.sub r.model.1 (by omega) (by omega)).symm) slots room

/-- Block 4 derives the token count, the position's KV displacement and
    the attention buffers from the saved entry state. -/
theorem position {c v a m pos token} (r : Ready c v m pos token) (reg : FirstLayer c a) (release : pos<512) :
    ∃ w, StepsLe Img.image 16 (atBlock 4 (b4 π) a m) (atBlock 5 (b5 π) w (Slot.record (sp c) m (posSlots pos))) ∧
      PositionRegs c w pos ∧ KeptBytes m (Slot.record (sp c) m (posSlots pos)) ((posSlots pos).map (Slot.range (sp c))) := by
  let st := sp c
  have extend : (BitVec.ofNat 32 pos).setWidth 64=BitVec.ofNat 64 pos :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  have plus : (BitVec.ofNat 64 pos+1).setWidth 32=BitVec.ofNat 32 (pos+1) := by
    rw [BitVec.ofNat_add,BitVec.setWidth_add] <;> first | decide | simp
  have shift : cbwSpec 64 ((4096 : BitVec 32)*BitVec.ofNat 32 pos)=BitVec.ofNat 64 (pos*4096) := by
    change (BitVec.ofNat 32 4096*BitVec.ofNat 32 pos).signExtend 64=_
    rw [← BitVec.ofNat_mul,Matmul.signExtendIndex (by omega),Nat.mul_comm]
  have rd (i len : Nat) (fit : Fits i len 368) := fit.read r.stack.read
  have d136 : Readable m (st+136) 4 := rd 136 4 ⟨by decide,by decide⟩
  have d76 : Readable m (st+76) 4 := rd 76 4 ⟨by decide,by decide⟩
  have d56 : Readable m (st+56) 8 := rd 56 8 ⟨by decide,by decide⟩
  have d92 : Readable m (st+92) 4 := rd 92 4 ⟨by decide,by decide⟩
  have w40 : Writable Img.code m (st+40) 4 := r.stack.writeAt 40 4 (by decide) (by decide)
  have w88 : Writable Img.code m (st+88) 4 := r.stack.writeAt 88 4 (by decide) (by decide)
  have w232 : Writable Img.code m (st+232) 8 := r.stack.writeAt 232 8 (by decide) (by decide)
  have rd48 : Readable m (model c+48) 8 := (⟨by decide,by decide⟩ : Fits 48 8 264).read r.model
  have rd144 : Readable m (model c+144) 8 := (⟨by decide,by decide⟩ : Fits 144 8 264).read r.model
  have wt : memLoad (memStore m (st+40) (127 : BitVec 32)) (model c+48) 64=memLoad c.mem (model c+48) 64 := by
    exact r.modelSave [⟨40,32,127⟩] (fun _ h => (List.mem_singleton.mp h) ▸ ⟨by decide,by decide⟩) 48 64 ⟨by decide,by decide⟩
  have out : memLoad (memStore (memStore m (st+40) (127 : BitVec 32)) (st+88) (BitVec.ofNat 32 (pos+1))) (model c+144) 64=
      memLoad c.mem (model c+144) 64 := by
    let slots : List Slot := [⟨40,32,127⟩,⟨88,32,BitVec.ofNat 32 (pos+1)⟩]
    have room : ∀ s∈slots, Fits s.off (s.bits/8) 368 := by
      intro s hs; simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with h|h <;> subst s <;> constructor <;> dsimp only <;> decide
    have h := r.modelSave slots room 144 64 ⟨by decide,by decide⟩
    simp only [Slot.record,Slot.save,slots,List.foldl_cons,List.foldl_nil,
      show BitVec.ofNat 64 40=(40 : BitVec 64) by rfl,show BitVec.ofNat 64 88=(88 : BitVec 64) by rfl,
      show BitVec.ofNat 64 144=(144 : BitVec 64) by rfl] at h
    dsimp only [st]
    exact h
  have stack := reg.sp
  have head := reg.width
  have kv := r.locals.kvDim
  have posW := r.locals.position
  have ptr := r.locals.model
  have dim := r.locals.dim
  have run : ∃ w, (atBlock 4 (b4 π) a m).blockStep Img.image=.next (atBlock 5 (b5 π) w (Slot.record st m (posSlots pos))) ∧ PositionRegs c w pos := by
    simp only [word] at stack head; dsimp only [st] at d136 d76 d56 d92 w40 w88 w232 wt out
    unfold atBlock; rw [Thread.blockStep_enter lookup,b4_eval]
    simp only [stack,head,kv,posW,ptr,dim,extend,plus,shift,show ((128 : BitVec 64)-1).setWidth 32=127 by decide,
      show (4096 : BitVec 32).signExtend 64=4096 by decide,show (4096 : BitVec 64).setWidth 32=4096 by decide,
      show Img.image.code=Img.code by rfl,writable_memStore_iff,readable_memStore_iff,d136,d76,d56,d92,w40,w88,w232,rd48,rd144,wt,out,
      ↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    simp only [Slot.record,posSlots,Slot.save,List.foldl_cons,List.foldl_nil,st]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨reg.sp,rfl,rfl,rfl,rfl,rfl,reg.width,rfl,rfl,reg.x,reg.df,reg.controls⟩
  obtain ⟨w,go,ready⟩ := run
  exact ⟨w,StepsLe.blockAt lookup go (by decide),ready,Slot.frame ..⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
