import ProvableZdr.Llama2c.Compute.Forward.Entry.Dimensions
import ProvableZdr.Llama2c.Compute.Matmul.Arithmetic

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def row (c : Call) (token : Nat) := memLoad c.mem (model c+40) 64+BitVec.ofNat 64 (16384*token)
def x (c : Call) := memLoad c.mem (model c+136) 64
def embedSlots : List Slot := [⟨8,32,128⟩,⟨168,64,16384⟩]
def copyStore (c : Call) (pos : Nat) := Slot.record (sp c) (dimStore c pos) embedSlots
noncomputable def copyPC := π.pc code 42
noncomputable def pushed (c : Call) (pos : Nat) := memStore (copyStore c pos) (sp c-8) copyPC

theorem rowOffset (token : Nat) (bound : token<32000) :
    cbwSpec 64 ((4096 : BitVec 32)*BitVec.ofNat 32 token) <<< 2=BitVec.ofNat 64 (16384*token) := by
  change (BitVec.ofNat 32 4096*BitVec.ofNat 32 token).signExtend 64 <<< 2=_
  rw [← BitVec.ofNat_mul,Matmul.signExtendIndex (by omega),BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul]; congr 1; omega

structure CopyArgs (c : Call) (a : Regs) (token : Nat) : Prop where
  sp : word a 4=Entry.sp c-8
  source : word a 6=row c token
  dst : word a 7=x c
  bytes : word a 2=16384
  model : word a 3=Entry.model c
  x : word a 14=Entry.x c
  df : a[22]=c.args[22]
  controls : savedControls a=savedControls c.args

/-- Check the head-size signed division, the 32-bit token multiplication and
    the scaled 64-bit source address at the embedding memcpy call. -/
theorem embedding {v c pos token} (cfg : Config c) (p : Dimensions c v) (tok : (word c.args 6).setWidth 32=BitVec.ofNat 32 token)
    (bound : token<32000) (push : Writable Img.code c.mem (sp c-8) 8) :
    ∃ a, (atBlock 2 (b2 π) v (dimStore c pos)).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "memcpy" a (pushed c pos) [.call "forward" 3 (some ⟨64,copyPC⟩)]) ∧ CopyArgs c a token := by
  let slots := entrySlots c ++ dimSlots pos
  have room : ∀ s∈slots, Fits s.off (s.bits/8) 368 := by
    intro s hs
    simp only [slots,entrySlots,pushes,dimSlots,dimsBeforeHidden,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst s <;> constructor <;> dsimp only <;> decide
  have state : Slot.record (sp c) c.mem slots=dimStore c pos := by simp only [slots,Slot.record,List.foldl_append,dimStore,initialStore]
  have emb : memLoad (dimStore c pos) (model c+40) 64=memLoad c.mem (model c+40) 64 := state ▸ cfg.field slots room 40 64 ⟨by decide,by decide⟩
  have f := Slot.frame (sp c) c.mem slots
  rw [state] at f
  have rd : Readable (dimStore c pos) (model c+40) 8 := f.readable ((⟨by decide,by decide⟩ : Fits 40 8 264).read cfg.read)
  have w8 : Writable Img.code (dimStore c pos) (sp c+8) 4 := f.writable (cfg.stack.writeAt 8 4 (by decide) (by decide))
  have w168 : Writable Img.code (dimStore c pos) (sp c+168) 8 := f.writable (cfg.stack.writeAt 168 8 (by decide) (by decide))
  have wr : Writable Img.code (dimStore c pos) (sp c-8) 8 := f.writable push
  have yes : IdivDefined (cwdSpec (4096 : BitVec 32) ++ (4096 : BitVec 32)) (32 : BitVec 32) := by decide
  have quot : (idivResult (cwdSpec (4096 : BitVec 32) ++ (4096 : BitVec 32)) (32 : BitVec 32)).1=128 := by decide
  have tokenEq := p.token.trans tok
  have st := p.sp
  have dim := p.width
  have h := p.heads
  have len := p.stride
  have m := p.model
  have result := p.x
  simp only [word] at st dim h len m tokenEq result
  unfold atBlock; rw [Thread.blockStep_enter lookup,b2_eval]
  simp only [st,dim,h,len,m,tokenEq,result,show (4096 : BitVec 64).setWidth 32=4096 by decide,
    show ((4096 : BitVec 64) <<< 2)=16384 by decide,yes,quot,rowOffset token bound,emb,
    writable_memStore_iff,show Img.image.code=Img.code by rfl,rd,w8,w168,wr,↓reduceIte,Thread.transfer_call_fn]
  simp only [pushed,copyStore,Slot.record,Slot.save,embedSlots,List.foldl_cons,List.foldl_nil,copyPC]
  refine ⟨?_,?go,?_⟩
  case go => rfl
  exact ⟨rfl,rfl,rfl,rfl,p.model,p.x,p.df,p.controls⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
