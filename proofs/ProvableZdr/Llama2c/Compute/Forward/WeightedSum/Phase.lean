import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Frame
import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Rows

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def valuesBase (v : Regs) (m : KernelData) := memLoad m (Clear.transformer m (word v 4)+256) 64
def source (v : Regs) (m : KernelData) := valuesBase v m + (word v 12 <<< 2)

structure BeforeClear (cm : CodeMap) (π : Placement) (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  space : Clear.Space cm π m (word v 4)
  position : pos<512
  mx : MxcsrMasked v
  df : v[22].get 1=0
  width : word v 3=128
  bytes : word v 9=512
  stop : word v 13 = cursor (word v 5) 4 (pos+1)
  groups : memLoad m (word v 4+44) 32=32
  bound : memLoad m (word v 4+40) 32=127
  indexStride : memLoad m (word v 4+16) 64=4096
  byteStride : memLoad m (word v 4+48) 64=16384
  model : Readable m (Clear.transformer m (word v 4)+256) 8
  modelApart : ∀ r ∈ Clear.writes (word v 4) (Clear.output m (word v 4)),
    Apart m (Clear.transformer m (word v 4)+256) 8 r.1 r.2
  values : Readable m (source v m) (16384*pos+512)
  scores : Readable m (word v 5) (4*(pos+1))
  output : Readable m (Clear.output m (word v 4)) 512
  separateValues : NumDisjoint (source v m,16384*pos+512) (Clear.output m (word v 4),512)
  separateStack : NumDisjoint (word v 4,64) (Clear.output m (word v 4),512)
  bottom : 8≤(word v 4).toNat

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Clear one complete head and accumulate all value-cache rows through pos.
    The callee contract is for musl memset. All other hypotheses describe the
    caller at block 78, before any spills or writes to the output. -/
theorem phase {cost : Nat} (fill : SatisfiesWithin img "memset" (Clear.spec img.code) (fun _ => cost))
    {v : Regs} {m pos} (p : BeforeClear img.code π v m pos) :
    ∃ w n, StepsLe img (48+cost+618*(pos+1)) (atBlock 78 (b78 π) v m) (atBlock 97 (b97 π) w n) ∧
      word w 0=cursor (source v m) 16384 (pos+1) ∧ word w 1=Clear.output m (word v 4) ∧ word w 3=128 ∧ word w 4=word v 4 ∧
      word w 5=word v 13 ∧ word w 12=cursor (word v 12) 4096 (pos+1) ∧ word w 13=word v 13 ∧
      word w 14=word v 14 ∧ word w 15=Clear.transformer m (word v 4) ∧ word w 8=Clear.headBase m (word v 4) ∧
      word w 9=512 ∧ word w 11=valuesBase v m ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      KeptBytes m n (Clear.writes (word v 4) (Clear.output m (word v 4))) := by
  obtain ⟨a,k,clear,r,frame,fromSpills,_⟩ := Clear.run lookup fill p.space p.bytes p.df
  have cacheEq : cache a k=valuesBase v m := by
    unfold cache valuesBase; rw [r.model]
    exact frame.load p.model.1 p.modelApart
  have src : firstValue a k=source v m := by simp only [firstValue,source,cacheEq,r.r12]
  have ready : AfterClear img a k pos := by
    refine ⟨p.position,MxcsrMasked.of_saved r.controls p.mx,r.bx.trans p.width,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      p.space.injective.of_space frame.space,?_,?_⟩
    · rw [r.r13,r.bp,p.stop]
    · rw [r.sp]; simpa using frame.readable ((⟨by decide,by decide⟩ : Fits 0 56 64).read p.space.stack)
    · rw [r.sp]; exact (Clear.load (off:=44) (bits:=32) p.space p.bottom p.separateStack frame ⟨by decide,by decide⟩ (by decide)).trans p.groups
    · rw [r.sp]; exact (Clear.load (off:=40) (bits:=32) p.space p.bottom p.separateStack frame ⟨by decide,by decide⟩ (by decide)).trans p.bound
    · rw [r.sp]; exact (Clear.load (off:=16) (bits:=64) p.space p.bottom p.separateStack frame ⟨by decide,by decide⟩ (by decide)).trans p.indexStride
    · rw [r.sp]; exact (Clear.load (off:=48) (bits:=64) p.space p.bottom p.separateStack frame ⟨by decide,by decide⟩ (by decide)).trans p.byteStride
    · rw [r.model]; exact frame.readable p.model
    · rw [src]; exact frame.readable p.values
    · rw [r.bp]; exact frame.readable p.scores
    · rw [r.ptr]; exact frame.readable p.output
    · rw [r.ptr]; exact frame.writable p.space.writable
    · rw [src,r.ptr]; exact p.separateValues
    · rw [r.sp,r.ptr]
      have sep := p.separateStack
      unfold NumDisjoint at sep ⊢; dsimp only at sep ⊢; omega
  obtain ⟨w,n,work,ax,out,headWidth,sp,bp,r12,r13,r14,r15,r8,r9,r11,df,ctrl,changed⟩ := rows lookup ready
  obtain ⟨width,base⟩ := Clear.saved p.space p.bottom p.separateStack fromSpills
  rw [r.sp] at r8 r9
  rw [r.ptr] at changed
  have member_ : (Clear.output m (word v 4),512) ∈ Clear.writes (word v 4) (Clear.output m (word v 4)) := by simp [Clear.writes]
  exact ⟨w,n,(clear.trans work).mono (by omega),by rw [ax,src],out.trans r.ptr,headWidth,sp.trans r.sp,bp.trans r.r13,
    by rw [r12,r.r12],r13.trans r.r13,(congrArg (Value.get 64) r14).trans r.r14,(congrArg (Value.get 64) r15).trans r.model,
    r8.trans base,r9.trans (width.trans p.bytes),r11.trans cacheEq,df.trans r.df,ctrl.trans r.controls,
    frame.extend changed member_ (Nat.le_refl _) (Nat.le_refl _) p.output.1⟩

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum
