import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Quantize

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
private noncomputable abbrev img := Img.image

theorem Held.ofLive {v w} (r : RMSNorm.Live v w) : Held v w := by
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := r.kept
  exact ⟨congrArg (Value.get 64) sp,⟨congrArg (Value.get 64) bx,congrArg (Value.get 64) bp,congrArg (Value.get 64) r12,
    congrArg (Value.get 64) r13,congrArg (Value.get 64) r14,congrArg (Value.get 64) r15,ctrl⟩,
    congrArg (Value.get 64) r.r8,congrArg (fun x => (Value.get 64 x).setWidth 32) r.r9,congrArg (Value.get 64) r.r10,
    congrArg (fun x => (Value.get 64 x).setWidth 32) r.r11,congrArg (fun x => (Value.get 128 x).setWidth 32) r.xmm3⟩

theorem Input.of_held {v w m} (p : Input v m) (r : Held v w) : Input w m := by
  have wt : word w 12+word w 10=word v 12+word v 10 := by rw [r.kept.2.2.1,r.r10]
  exact ⟨r.sp.symm ▸ p.call,p.eps,p.unit,r.sp.symm ▸ p.stack,r.sp.symm ▸ p.dim,r.r9.trans p.bound,
    r.kept.2.2.2.2.1.symm ▸ p.x,wt.symm ▸ p.weights,r.kept.1.symm ▸ p.dst,by rw [wt,r.kept.1]; exact p.apartW,
    by rw [r.kept.2.2.2.2.1,r.kept.1]; exact p.apartX,by rw [r.sp,r.kept.1]; exact p.apartDim⟩

theorem Held.sameNormWrites {v w} (r : Held v w) : normWrites w=normWrites v := by unfold normWrites; rw [r.sp,r.kept.1]

theorem Held.samePreparedWrites {v w} (r : Held v w) (pos : Nat) : preparedWrites w pos=preparedWrites v pos := by
  unfold preparedWrites; rw [r.sameNormWrites,r.sp]; rfl

theorem Held.layout {v w} (r : Held v w) (m q s) : quantLayout w m q s=quantLayout v m q s := by
  unfold quantLayout; rw [r.sp,r.kept.1]

theorem QuantInput.of_held {v w m pos q s} (u : QuantInput v m pos q s) (r : Held v w) : QuantInput w m pos q s := by
  refine ⟨r.sp.symm ▸ u.stack,u.release,r.kept.2.2.2.1.trans u.position,r.sp.symm ▸ u.stackPosition,?_,r.sp.symm ▸ u.count,?_,?_,?_,(r.layout m q s).symm ▸ u.space,?_,?_,?_,r.r11.trans u.headWidth,?_⟩
  · rw [r.samePreparedWrites,r.layout,r.sp]; exact u.keepPosition
  · rw [r.sameNormWrites,r.sp]; exact u.countApart
  · rw [r.sameNormWrites,r.sp]; exact u.dimApart
  · rw [r.samePreparedWrites,r.sp]; exact u.ptrApart
  · rw [r.layout,r.samePreparedWrites,r.sp]; exact u.descriptor
  · rw [r.samePreparedWrites,r.sp]; exact u.group
  · rw [r.layout,r.sp]; exact u.keepFields
  · rw [r.layout,r.sp]; exact u.keepWidth

theorem QueryReady.of_held {v a w m n pos} (q : QueryReady a w m n pos) (r : Held v a)
    (df : a[22]=v[22]) : QueryReady v w m n pos := by
  refine ⟨q.sp.trans r.sp,q.input.trans r.kept.1,?_,q.dim,q.position.trans r.kept.2.2.2.1,
    q.residual.trans r.kept.2.2.2.2.1,q.r15.trans r.kept.2.2.2.2.2.1,r.sp ▸ q.width,
    r.sp ▸ q.fields.of_held r,r.sp ▸ q.stackPosition,r.sp ▸ q.savedPosition,r.sp ▸ q.savedCount,q.df.trans df,q.controls.trans r.kept.2.2.2.2.2.2⟩
  rw [q.ptr,r.sp]

/-- The first-layer and later-layer scan entry share block 7. Reduce all
    4,096 floats, scale them and quantize the result at the layer's QKV input. -/
theorem reduce {v m pos q s} (p : Input v m) (u : QuantInput v m pos q s) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 248402 (atBlock 7 (b7 π) v m) (atBlock 28 (b28 π) w n) ∧
      QueryReady v w m n pos ∧ KeptBytes m n (preparedWrites v pos ++ (setupWrites (word v 4) ++ (quantLayout v m q s).writes)) := by
  have rd := (⟨by decide,by decide⟩ : Fits 92 4 96).read p.stack
  obtain ⟨a,scan,live⟩ := RMSNorm.reduce lookup .attention (v:=v) (m:=m) ⟨rd,p.dim⟩ (fun h => by cases h) mx p.x
  have r := Held.ofLive live
  obtain ⟨w,n,run,out,f⟩ := quantize (p.of_held r) (u.of_held r) (r.kept.masked mx)
  rw [r.samePreparedWrites,r.layout,r.sp] at f
  exact ⟨w,n,scan.trans run,out.of_held r (Basic.Direction.steps Basic.Direction.frozen lookup (b:=7) (body:=b7 π) rfl scan),f⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
