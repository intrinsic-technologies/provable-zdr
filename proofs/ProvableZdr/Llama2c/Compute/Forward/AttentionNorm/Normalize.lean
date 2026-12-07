import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Pack
import ProvableZdr.Llama2c.Basic.Direction.Frozen

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
private noncomputable abbrev img := Img.image

structure Input (v : Regs) (m : KernelData) : Prop where
  call : CallSpace m (word v 4)
  eps : Readable m epsilon 4
  unit : Readable m one 4
  stack : Readable m (word v 4) 96
  dim : memLoad m (word v 4+92) 32=4096
  bound : (word v 9).setWidth 32=4095
  x : Readable m (word v 14) 16384
  weights : Readable m (word v 12+word v 10) 16384
  dst : Writable img.code m (word v 3) 16384
  apartW : NumDisjoint (word v 12+word v 10,16384) (word v 3,16384)
  apartX : NumDisjoint (word v 14,16384) (word v 3,16384)
  apartDim : NumDisjoint (word v 4+92,4) (word v 3,16384)

private theorem dimKept {m n sp} (f : KeptBytes m n (writes sp)) (s : CallSpace m sp)
    (stk : Readable m sp 96) : memLoad n (sp+92) 32=memLoad m (sp+92) 32 := by
  have rd := (⟨by decide,by decide⟩ : Fits 92 4 96).read stk
  have a : (sp+92).toNat=sp.toNat+92 := toNat_add_ofNat stk.1 (by decide : 92<96)
  have off (i len : Nat) (fit : Fits i len 68) :
      (sp+BitVec.ofNat 64 i).toNat+len≤Memory.userLimit ∧ NumDisjoint (sp+92,4) (sp+BitVec.ofNat 64 i,len) := by
    have b := (fit.read s.stack.read).1
    have pos := fit.positive
    have end_ := fit.ending
    have addr := toNat_add_ofNat s.stack.low (by omega : i<68)
    exact ⟨b,Or.inr (by change (sp+BitVec.ofNat 64 i).toNat+len≤(sp+92).toNat; omega)⟩
  apply f.load_disj s.injective rd.1
  intro r hr
  change r ∈ [(sp+32,4),(sp+24,4),(sp+16,8),(sp+8,8),(sp+64,4),(sp-8,8)] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h
  · exact h ▸ off 32 4 ⟨by decide,by decide⟩
  · exact h ▸ off 24 4 ⟨by decide,by decide⟩
  · exact h ▸ off 16 8 ⟨by decide,by decide⟩
  · exact h ▸ off 8 8 ⟨by decide,by decide⟩
  · exact h ▸ off 64 4 ⟨by decide,by decide⟩
  · subst r
    have addr : (sp-8).toNat=sp.toNat-8 := rsp_sub_toNat s.low
    have low := s.low
    exact ⟨s.push.1,Or.inr (by change (sp-8).toNat+8≤(sp+92).toNat; omega)⟩

/-- Normalize the attention input after the sum-of-squares reduction. Both
    square-root paths and all 1,024 packed stores reach the QKV preparation. -/
theorem normalize {v m} (p : Input v m) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 8252 (atBlock 13 (b13 π) v m) (atBlock 26 (b26 π) w n) ∧
      Held v w ∧ w[22]=v[22] ∧ KeptBytes m n (writes (word v 4) ++ [(word v 3,16384)]) := by
  obtain ⟨a,k,root,r,f⟩ := reciprocal p.call p.eps p.unit mx
  have rd := (⟨by decide,by decide⟩ : Fits 92 4 96).read p.stack
  have dim := (dimKept f p.call p.stack).trans p.dim
  have x := r.kept.2.2.2.2.1
  have weights : word a 12+word a 10=word v 12+word v 10 := by rw [r.kept.2.2.1,r.r10]
  obtain ⟨b,check,t,edi⟩ := pack (r.sp.symm ▸ f.readable rd) (r.sp.symm ▸ dim) (r.r9.trans p.bound)
    (x.symm ▸ f.readable p.x) (weights.symm ▸ f.readable p.weights) (r.kept.1.symm ▸ f.writable p.dst)
    (by rw [weights,r.kept.1]; exact p.apartW) (by rw [x,r.kept.1]; exact p.apartX)
  have bLive := r.trans t
  have bWeight : RMSNorm.Scale.weightsAt .attention b=word v 12+word v 10 := by
    change word b 12+word b 10=_; rw [bLive.kept.2.2.1,bLive.r10]
  have out : RMSNorm.Scale.dst .attention b=word v 3 := bLive.kept.1
  obtain ⟨w,n,scale,kept,g⟩ := RMSNorm.Scale.phase lookup .attention (v:=b) (m:=k)
    ⟨bLive.sp.symm ▸ f.readable rd,bLive.sp.symm ▸ dim⟩ (fun _ => edi)
    (bLive.kept.2.2.2.2.1.symm ▸ f.readable p.x) (bWeight.symm ▸ f.readable p.weights)
    (out.symm ▸ f.writable p.dst) (bLive.kept.masked mx)
    (fun _ => by rw [bLive.sp,out]; exact Apart.of_space' f.space (p.call.injective.apart rd.1 p.dst.1 p.apartDim))
  rw [out] at g
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := kept.kept
  have endRegs : Held b w := ⟨congrArg (Value.get 64) sp,⟨congrArg (Value.get 64) bx,congrArg (Value.get 64) bp,
    congrArg (Value.get 64) r12,congrArg (Value.get 64) r13,congrArg (Value.get 64) r14,congrArg (Value.get 64) r15,ctrl⟩,
    congrArg (Value.get 64) kept.r8,congrArg (fun z => (Value.get 64 z).setWidth 32) kept.r9,congrArg (Value.get 64) kept.r10,
    congrArg (fun z => (Value.get 64 z).setWidth 32) kept.r11,congrArg (fun z => (Value.get 128 z).setWidth 32) kept.xmm3⟩
  have path := (root.trans check).trans scale
  exact ⟨w,n,path,bLive.trans endRegs,Basic.Direction.steps Basic.Direction.frozen lookup (b:=13) (body:=b13 π) rfl path,f.trans g⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
