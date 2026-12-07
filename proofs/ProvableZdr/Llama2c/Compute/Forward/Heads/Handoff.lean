import ProvableZdr.Llama2c.Compute.Forward.Heads.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

structure Outer (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  stack : Readable m (word v 4) 280
  apart : ∀ h<32, NumDisjoint (word v 4,280) (Scores.headRow v m h,4*(pos+1)) ∧
    NumDisjoint (word v 4,280) (output v m h,512)
  dim : memLoad m (word v 4+276) 32=4096

structure ProjectionRegs (v w : Regs) (m : KernelData) (pos : Nat) : Prop where
  model : word w 3=Scores.model v m
  sp : word w 4=word v 4
  width : word w 9=128
  dim : word w 12=4096
  scoresEnd : word w 13=WeightedSum.cursor (Scores.headRow v m 31) 4 (pos+1)
  residual : word w 14=memLoad m (word v 4+264) 64
  savedModel : word w 15=Scores.model v m
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Reload the original residual pointer and embedding width after all heads.
    The next instruction sequence calls quantize on the attention output. -/
theorem handoff {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+8) (atBlock 46 (b46 π) v m) (atBlock 99 (b99 π) w n) ∧
      ProjectionRegs v w m pos ∧ KeptBytes m n (writesFrom v m pos 32 0) ∧
      ∃ a, State v a m n 32 := by
  obtain ⟨a,n,heads,s,e,f⟩ := run fill p
  have lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
    (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  have ptr : memLoad n (word a 4+264) 64=memLoad m (word v 4+264) 64 := by
    rw [s.sp]; exact outerField p f outer.stack (⟨by decide,by decide⟩ : Fits 264 (64/8) 280) (by decide) outer.apart
  have dim : memLoad n (word a 4+276) 32=4096 := by
    rw [s.sp]; exact (outerField p f outer.stack (⟨by decide,by decide⟩ : Fits 276 (32/8) 280) (by decide) outer.apart).trans outer.dim
  have rr : Readable n (word a 4+264) 8 := by rw [s.sp]; exact f.readable ((⟨by decide,by decide⟩ : Fits 264 8 280).read outer.stack)
  have rd : Readable n (word a 4+276) 4 := by rw [s.sp]; exact f.readable ((⟨by decide,by decide⟩ : Fits 276 4 280).read outer.stack)
  have move : ∃ w, (atBlock 98 (b98 π) a n).blockStep img=.next (atBlock 99 (b99 π) w n) ∧ ProjectionRegs v w m pos := by
    have width := s.width
    simp only [word] at ptr dim rr rd width
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b98_eval]
    simp only [rr,rd,ptr,dim,width,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨e.model,s.sp,rfl,rfl,e.scoresEnd,rfl,e.savedModel,s.df,s.controls⟩
  obtain ⟨w,step,live⟩ := move
  exact ⟨w,n,heads.trans (StepsLe.blockAt lookup step (by decide : max 1 (counts 98).length≤8)),live,f,a,s⟩

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
