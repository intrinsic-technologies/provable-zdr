import ProvableZdr.Llama2c.Compute.Forward.Entry.Copy
import ProvableZdr.Llama2c.Compute.Forward.Entry.Locals

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
open Projection (Outside)
private noncomputable abbrev img := Img.image
set_option maxRecDepth 18000

structure Ready (c : Call) (v : Regs) (m : KernelData) (pos token : Nat) : Prop where
  copied : Copied c v m pos token
  locals : Locals c pos m
  stack : Musl.Fmt.Region m (sp c) 368
  model : Readable m (Entry.model c) 264
  modelStack : Apart m (Entry.model c) 264 (sp c) 368
  fields : ∀ off bits, Fits off (bits/8) 264 →
    memLoad m (Entry.model c+BitVec.ofNat 64 off) bits=memLoad c.mem (Entry.model c+BitVec.ofNat 64 off) bits

theorem Copied.ready {c pos token v n} (p : CopyInput c pos token) (r : Copied c v n pos token)
    (keepStack : Outside (Entry.sp c,368) (copyWrites c)) (keepModel : Outside (Entry.model c,264) (copyWrites c)) : Ready c v n pos token := by
  have f := Slot.frame (Entry.sp c) c.mem (copySlots c pos)
  rw [copySlots_record] at f
  have after := p.config.stack.ofSpace f.space
  have all := f.trans r.copy
  have room : ∀ s∈copySlots c pos, Fits s.off (s.bits/8) 368 := by
    intro s hs
    simp only [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst s <;> constructor <;> dsimp only <;> decide
  refine ⟨r,(locals pos p.config.stack).after after.read (p.injective.of_space f.space) r.copy keepStack,
    p.config.stack.ofSpace all.space,all.readable p.config.read,Apart.of_space' all.space p.config.apart,?_⟩
  intro off bits fit
  have original := p.config.field _ room off bits fit
  rw [copySlots_record] at original
  exact (keepModel.field r.copy (p.injective.of_space f.space) (f.readable p.config.read) fit).trans original

structure FirstLayer (c : Call) (w : Regs) : Prop where
  sp : word w 4=Entry.sp c
  model : word w 3=Entry.model c
  x : word w 14=Entry.x c
  width : word w 11=128
  df : w[22]=c.args[22]
  controls : savedControls w=savedControls c.args

/-- With the 32-layer configuration, the post-memcpy layer-count test
    enters initialization, loading the saved 128-float head width. -/
theorem layerBranch {v c m pos token} (cfg : Config c) (r : Ready c v m pos token) :
    ∃ w, StepsLe img 4 (atBlock 3 (b3 π) v m) (atBlock 4 (b4 π) w m) ∧ FirstLayer c w := by
  have sp0 := r.copied.sp
  have model0 := r.copied.model
  have count : memLoad m (model c+8) 32=32 := (r.fields 8 32 ⟨by decide,by decide⟩).trans cfg.layers
  have read : Readable m (model c+8) 4 := (⟨by decide,by decide⟩ : Fits 8 4 264).read r.model
  have width := r.locals.headWidth
  have rd : Readable m (sp c+8) 4 := r.stack.readAt 8 4 (by decide) (by decide)
  have go : ∃ w, (atBlock 3 (b3 π) v m).blockStep img=.next (atBlock 4 (b4 π) w m) ∧ FirstLayer c w := by
    simp only [word] at sp0 model0
    unfold atBlock; rw [Thread.blockStep_enter lookup,b3_eval]
    simp only [sp0,model0,count,read,rd,width,↓reduceIte]
    change ∃ w, Thread.transfer img _ _ _ (.jump _)=_ ∧ FirstLayer c w
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.copied.sp,r.copied.model,r.copied.x,rfl,r.copied.df,r.copied.controls⟩
  obtain ⟨w,go,r⟩ := go
  exact ⟨w,StepsLe.blockAt lookup go (by decide),r⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
