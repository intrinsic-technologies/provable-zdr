import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Setup

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

structure AfterClear (img : Image KernelData) (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  position : pos<512
  mx : MxcsrMasked v
  width : word v 3=128
  stop : word v 13 = cursor (word v 5) 4 (pos+1)
  stack : Readable m (word v 4) 56
  groups : memLoad m (word v 4+44) 32=32
  bound : memLoad m (word v 4+40) 32=127
  indexStride : memLoad m (word v 4+16) 64=4096
  byteStride : memLoad m (word v 4+48) 64=16384
  model : Readable m (word v 15+256) 8
  values : Readable m (firstValue v m) (16384*pos+512)
  scores : Readable m (word v 5) (4*(pos+1))
  output : Readable m (word v 0) 512
  writable : Writable img.code m (word v 0) 512
  injective : AllInjective m
  separateValues : NumDisjoint (firstValue v m,16384*pos+512) (word v 0,512)
  separateStack : NumDisjoint (word v 4,56) (word v 0,512)

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Run the entire value phase after memset returns. Its returned destination
    is the head output and the transformer's value cache supplies every row. -/
theorem rows {v : Regs} {m pos} (p : AfterClear img v m pos) :
    ∃ w n, StepsLe img (31+618*(pos+1)) (atBlock 79 (b79 π) v m) (atBlock 97 (b97 π) w n) ∧
      word w 0=cursor (firstValue v m) 16384 (pos+1) ∧ word w 1=word v 0 ∧ word w 3=128 ∧ word w 4=word v 4 ∧
      word w 5=word v 13 ∧ word w 12=cursor (word v 12) 4096 (pos+1) ∧ word w 13=word v 13 ∧
      w[14]=v[14] ∧ w[15]=v[15] ∧ word w 8=memLoad m (word v 4+24) 64 ∧
      word w 9=memLoad m (word v 4+8) 64 ∧ word w 11=cache v m ∧
      w[22]=v[22] ∧ savedControls w=savedControls v ∧ KeptBytes m n [(word v 0,512)] := by
  obtain ⟨a,setup,r⟩ := init lookup p.width p.stack p.model p.groups
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := r.kept
  have aSp : word a 4=word v 4 := congrArg (Value.get 64) sp
  have aBp : word a 5=word v 5 := congrArg (Value.get 64) bp
  have ax : word a 13=word v 13 := congrArg (Value.get 64) r13
  have h : Inputs img a m pos := by
    refine ⟨p.position,MxcsrMasked.of_saved ctrl p.mx,r.limit,(congrArg (Value.get 64) bx).trans p.width,?_,?_,?_,?_,?_,
      ?_,p.injective,?_,?_,?_,?_,?_⟩
    all_goals simp only [ax,aSp,aBp,r.values,r.out]
    · exact p.stop
    · exact p.values
    · exact p.scores
    · exact p.output
    · exact p.writable
    · exact p.stack
    · exact p.separateValues
    · exact p.separateStack
    · exact p.bound
    · exact p.indexStride
    · exact p.byteStride
  obtain ⟨w,n,body,post,frame⟩ := run lookup h
  rw [r.out] at frame
  exact ⟨w,n,(setup.trans body).mono (by omega),by rw [post.source,r.values],post.out.trans r.out,post.width,post.sp.trans aSp,
    by rw [post.score,aBp,← p.stop],by rw [post.index,show word a 12=word v 12 from congrArg (Value.get 64) r12],
    post.stop.trans ax,post.head.trans r14,post.transformer.trans r15,(congrArg (Value.get 64) post.r8).trans r.headBase,
    (congrArg (Value.get 64) post.r9).trans r.width,(congrArg (Value.get 64) post.r11).trans r.cache,
    post.df.trans r.df,post.controls.trans ctrl,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum
