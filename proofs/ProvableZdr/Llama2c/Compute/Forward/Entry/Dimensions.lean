import ProvableZdr.Llama2c.Compute.Forward.Entry.Prologue
import ProvableZdr.Llama2c.Img.Evals47

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

def dimsBeforeHidden (pos : Nat) : List Slot :=
  [⟨76,32,BitVec.ofNat 32 pos⟩,⟨92,32,4096⟩,⟨136,32,4096⟩,⟨216,64,4096⟩,⟨140,32,1⟩]
def dimSlots (pos : Nat) := dimsBeforeHidden pos ++ [⟨272,32,11008⟩]
def dimStore (c : Call) (pos : Nat) := Slot.record (sp c) (initialStore c) (dimSlots pos)

structure Dimensions (c : Call) (w : Regs) : Prop where
  sp : word w 4=Entry.sp c
  width : word w 8=4096
  heads : (word w 1).setWidth 32=32
  stride : word w 7=4096
  model : word w 3=Entry.model c
  token : (word w 6).setWidth 32=(word c.args 6).setWidth 32
  x : word w 14=memLoad c.mem (Entry.model c+136) 64
  df : w[22]=c.args[22]
  controls : savedControls w=savedControls c.args

/-- The two signed divisions in block 1 produce KV dimension 4,096 and one
    query group per KV head. Load the linked transformer's hidden dimension
    and save the values in the caller's fixed layout. -/
theorem dimensions {v c pos} (cfg : Config c) (p : Prologue c v) (idx : (word c.args 2).setWidth 32=BitVec.ofNat 32 pos) :
    ∃ w, StepsLe Img.image 14 (atBlock 1 (b1 π) v (initialStore c)) (atBlock 2 (b2 π) w (dimStore c pos)) ∧
      Dimensions c w ∧ KeptBytes (initialStore c) (dimStore c pos) ((dimSlots pos).map (Slot.range (sp c))) := by
  let m := initialStore c
  let k := Slot.record (sp c) m (dimsBeforeHidden pos)
  have f := Slot.frame (sp c) c.mem (entrySlots c)
  have earlier : Musl.Fmt.Region m (sp c) 368 := cfg.stack.ofSpace f.space
  have hidden : memLoad k (model c+4) 32=11008 := by
    have room : ∀ s∈entrySlots c ++ dimsBeforeHidden pos, Fits s.off (s.bits/8) 368 := by
      intro s hs
      simp only [entrySlots,pushes,dimsBeforeHidden,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with h|h|h|h|h|h|h|h|h|h|h|h <;> subst s <;> constructor <;> dsimp only <;> decide
    exact (cfg.field _ room 4 32 ⟨by decide,by decide⟩).trans cfg.hidden
  have w76 : Writable Img.code m (sp c+76) 4 := earlier.writeAt 76 4 (by decide) (by decide)
  have w92 : Writable Img.code m (sp c+92) 4 := earlier.writeAt 92 4 (by decide) (by decide)
  have w136 : Writable Img.code m (sp c+136) 4 := earlier.writeAt 136 4 (by decide) (by decide)
  have w216 : Writable Img.code m (sp c+216) 8 := earlier.writeAt 216 8 (by decide) (by decide)
  have w140 : Writable Img.code m (sp c+140) 4 := earlier.writeAt 140 4 (by decide) (by decide)
  have w272 : Writable Img.code m (sp c+272) 4 := earlier.writeAt 272 4 (by decide) (by decide)
  have rd : Readable m (model c+4) 4 := f.readable ((⟨by decide,by decide⟩ : Fits 4 4 264).read cfg.read)
  have ok1 : IdivDefined (cwdSpec ((4096 : BitVec 32)*32) ++ (4096 : BitVec 32)*32) (32 : BitVec 32) := by decide
  have ok2 : IdivDefined (cwdSpec (32 : BitVec 32) ++ (32 : BitVec 32)) (32 : BitVec 32) := by decide
  have quo1 : (idivResult (cwdSpec ((4096 : BitVec 32)*32) ++ (4096 : BitVec 32)*32) (32 : BitVec 32)).1=4096 := by decide
  have quo2 : (idivResult (cwdSpec (32 : BitVec 32) ++ (32 : BitVec 32)) (32 : BitVec 32)).1=1 := by decide
  have vsp := p.sp
  have vd := p.dim
  have vh := p.heads
  have vk := p.kv
  have vw := p.width
  have vm := p.model
  have vp := p.position.trans idx
  have go : ∃ w, (atBlock 1 (b1 π) v m).blockStep Img.image=.next (atBlock 2 (b2 π) w (dimStore c pos)) ∧ Dimensions c w := by
    change memLoad (memStore (memStore (memStore (memStore (memStore m (sp c+76) (BitVec.ofNat 32 pos))
      (sp c+92) (4096 : BitVec 32)) (sp c+136) (4096 : BitVec 32)) (sp c+216) (4096 : BitVec 64))
      (sp c+140) (1 : BitVec 32)) (model c+4) 32=11008 at hidden
    simp only [word] at vsp vd vh vk vw vm vp
    unfold atBlock; rw [Thread.blockStep_enter lookup,b1_eval]
    simp only [vsp,vd,vh,vk,vw,vm,vp,show (4096 : BitVec 64).setWidth 32=4096 by decide,
      ok1,ok2,quo1,quo2,show (4096 : BitVec 32).signExtend 64=4096 by decide,
      show Img.image.code=Img.code by rfl,writable_memStore_iff,readable_memStore_iff,w76,w92,w136,w216,w140,w272,rd,
      ↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    simp only [hidden]
    simp only [dimStore,dimSlots,dimsBeforeHidden,Slot.record,Slot.save,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨p.sp,p.width,p.heads,rfl,p.model,p.token,p.x,p.df,p.controls⟩
  obtain ⟨w,step,live⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),live,Slot.frame ..⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
