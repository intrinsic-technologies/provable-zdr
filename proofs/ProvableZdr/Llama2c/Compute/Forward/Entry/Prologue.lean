import ProvableZdr.Llama2c.Compute.Forward.Entry.Frame
import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root.Slow
import ProvableZdr.Llama2c.Img.Evals46

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

def model (c : Call) := word c.args 7

structure Config (c : Call) : Prop where
  stack : Musl.Fmt.Region c.mem (sp c) 368
  read : Readable c.mem (model c) 264
  apart : Apart c.mem (model c) 264 (sp c) 368
  dim : memLoad c.mem (model c) 32=4096
  heads : memLoad c.mem (model c+12) 32=32
  kvHeads : memLoad c.mem (model c+16) 32=32
  hidden : memLoad c.mem (model c+4) 32=11008
  layers : memLoad c.mem (model c+8) 32=32

theorem Config.field {c} (cfg : Config c) (slots : List Slot) (room : ∀ s∈slots, Fits s.off (s.bits/8) 368)
    (off bits : Nat) (fit : Fits off (bits/8) 264) :
    memLoad (Slot.record (sp c) c.mem slots) (model c+BitVec.ofNat 64 off) bits=memLoad c.mem (model c+BitVec.ofNat 64 off) bits := by
  have last := fit.ending
  have pos := fit.positive
  have addr := toNat_add_ofNat cfg.read.1 (by omega : off<264)
  apply Slot.outside cfg.stack (fit.read cfg.read) _ slots room
  exact (cfg.apart.symm.sub cfg.read.1 (by omega) (by omega)).symm

private theorem room {c} : ∀ s∈entrySlots c, Fits s.off (s.bits/8) 368 := by
  intro s hs
  simp only [entrySlots,pushes,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h|h|h|h|h|h|h <;> subst s <;> constructor <;> dsimp only <;> decide

structure Prologue (c : Call) (w : Regs) : Prop where
  sp : word w 4=Entry.sp c
  dim : (word w 0).setWidth 32=4096
  heads : (word w 1).setWidth 32=32
  kv : (word w 7).setWidth 32=32
  width : word w 8=4096
  model : word w 3=Entry.model c
  token : (word w 6).setWidth 32=(word c.args 6).setWidth 32
  position : (word w 2).setWidth 32=(word c.args 2).setWidth 32
  x : word w 14=memLoad c.mem (Entry.model c+136) 64
  df : w[22]=c.args[22]
  controls : savedControls w=savedControls c.args

/-- Enter at the frozen function entry and execute the six pushes, stack
    adjustment and initial transformer loads. The saved area already meets the
    exact epilogue contract for the original external call. -/
theorem prologue (c : Call) (cfg : Config c) (ret : c.Returnable) :
    ∃ w, StepsLe Img.image 14 (atBlock 0 (b0 π) c.args c.mem) (atBlock 1 (b1 π) w (initialStore c)) ∧
      Prologue c w ∧ Return.Saved c (initialStore c) (sp c) ∧ memLoad (initialStore c) (sp c+56) 64=model c ∧
      KeptBytes c.mem (initialStore c) ((entrySlots c).map (Slot.range (sp c))) := by
  let k := Slot.record (sp c) c.mem (pushes c)
  have pf := cfg.field (pushes c) (fun _ hs => room _ (List.mem_append_left _ hs))
  have d : memLoad k (model c) 32=4096 := by simpa using (pf 0 32 ⟨by decide,by decide⟩).trans (by simpa using cfg.dim)
  have h : memLoad k (model c+12) 32=32 := (pf 12 32 ⟨by decide,by decide⟩).trans cfg.heads
  have x : memLoad k (model c+136) 64=memLoad c.mem (model c+136) 64 := pf 136 64 ⟨by decide,by decide⟩
  have kv : memLoad (initialStore c) (model c+16) 32=32 := (cfg.field _ room 16 32 ⟨by decide,by decide⟩).trans cfg.kvHeads
  have r0 : Readable c.mem (model c) 4 := by simpa using (⟨by decide,by decide⟩ : Fits 0 4 264).read cfg.read
  have r12 : Readable c.mem (model c+12) 4 := (⟨by decide,by decide⟩ : Fits 12 4 264).read cfg.read
  have r16 : Readable c.mem (model c+16) 4 := (⟨by decide,by decide⟩ : Fits 16 4 264).read cfg.read
  have r136 : Readable c.mem (model c+136) 8 := (⟨by decide,by decide⟩ : Fits 136 8 264).read cfg.read
  have w352 : Writable Img.code c.mem (sp c+352) 8 := cfg.stack.writeAt 352 8 (by decide) (by decide)
  have w344 : Writable Img.code c.mem (sp c+344) 8 := cfg.stack.writeAt 344 8 (by decide) (by decide)
  have w336 : Writable Img.code c.mem (sp c+336) 8 := cfg.stack.writeAt 336 8 (by decide) (by decide)
  have w328 : Writable Img.code c.mem (sp c+328) 8 := cfg.stack.writeAt 328 8 (by decide) (by decide)
  have w320 : Writable Img.code c.mem (sp c+320) 8 := cfg.stack.writeAt 320 8 (by decide) (by decide)
  have w312 : Writable Img.code c.mem (sp c+312) 8 := cfg.stack.writeAt 312 8 (by decide) (by decide)
  have w56 : Writable Img.code c.mem (sp c+56) 8 := cfg.stack.writeAt 56 8 (by decide) (by decide)
  have push : word c.args 4-8=sp c+352 := by unfold sp Call.rsp; bv_omega
  have sub1 : Value.get 64 c.args[4]-16=sp c+344 := by unfold sp Call.rsp word; bv_omega
  have sub2 : Value.get 64 c.args[4]-24=sp c+336 := by unfold sp Call.rsp word; bv_omega
  have sub3 : Value.get 64 c.args[4]-32=sp c+328 := by unfold sp Call.rsp word; bv_omega
  have sub4 : Value.get 64 c.args[4]-40=sp c+320 := by unfold sp Call.rsp word; bv_omega
  have sub5 : Value.get 64 c.args[4]-48=sp c+312 := by unfold sp Call.rsp word; bv_omega
  have sub6 : Value.get 64 c.args[4]-304=sp c+56 := by unfold sp Call.rsp word; bv_omega
  have base : Value.get 64 c.args[4]-360=sp c := rfl
  have go : ∃ w, (atBlock 0 (b0 π) c.args c.mem).blockStep Img.image=.next (atBlock 1 (b1 π) w (initialStore c)) ∧ Prologue c w := by
    simp only [k,initialStore,entrySlots,pushes,Slot.record,Slot.save,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,
      model,word] at d h x kv r0 r12 r16 r136 push
    unfold atBlock; rw [Thread.blockStep_enter lookup,b0_eval]
    simp only [push,sub1,sub2,sub3,sub4,sub5,sub6,base,writable_memStore_iff,readable_memStore_iff,show Img.image.code=Img.code by rfl,
      w352,w344,w336,w328,w320,w312,w56,r0,r12,r16,r136,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    simp only [initialStore,entrySlots,pushes,Slot.record,Slot.save,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,word]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨rfl,?_,?_,?_,?_,rfl,rfl,rfl,x,rfl,rfl⟩
    · exact congrArg (fun z : BitVec 32 => (z.setWidth 64).setWidth 32) d
    · exact congrArg (fun z : BitVec 32 => (z.setWidth 64).setWidth 32) h
    · exact congrArg (fun z : BitVec 32 => (z.setWidth 64).setWidth 32) kv
    · exact congrArg (fun z : BitVec 32 => z.setWidth 64) d
  obtain ⟨w,move,live⟩ := go
  exact ⟨w,StepsLe.blockAt lookup move (by decide),live,saved cfg.stack ret,modelPtr cfg.stack,Slot.frame ..⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
