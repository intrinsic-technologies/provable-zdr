import ProvableZdr.Llama2c.Compute.Forward.FFN.Normalize

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Heads.Layer
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def normalizedWrites (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) :=
  beforeScale v m pos layer file q scale ++ [(normOutput v m,16384)]

structure QuantFields (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) : Prop where
  ptr : Projection.Outside (word v 4+112,8) (normalizedWrites v m pos layer file q scale)
  descriptor : Projection.Outside ((qLayout v m q scale).descriptor,16) (normalizedWrites v m pos layer file q scale)
  group : Projection.Outside (Quantize.groupSize Img.place_quantize,4) (normalizedWrites v m pos layer file q scale)

def hiddenWrites (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) :=
  normalizedWrites v m pos layer file q scale ++ (callWrites (word v 4) ++ (qLayout v m q scale).writes)

structure HiddenInput (v w : Regs) (m n : KernelData) (pos : Nat) : Prop where
  sp : word w 4=word v 4
  out : word w 3=normOutput v m
  weights : word w 5=memLoad m (Scores.model v m+56) 64
  savedWidth : memLoad n (word v 4+8) 32=128
  dim : word w 12=4096
  scoresEnd : word w 13=WeightedSum.cursor (Scores.headRow v m 31) 4 (pos+1)
  x : word w 14=memLoad m (word v 4+264) 64
  descriptor : word w 15=memLoad m (word v 4+112) 64
  controls : savedControls w=savedControls v

/-- Quantize the FFN RMSnorm output for both hidden projections. The hidden
    quantizer reuses the input descriptor and scale storage of the attention
    output quantizer, and reloads the descriptor from the original frame. -/
theorem quantize {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos)
    (quant : Quantizer v m q scale pos) (pr : Projector v m pos layer file q scale) (safe : Fields v m pos layer file q scale)
    (s : ScaleInput v m pos layer file q scale) (fields : QuantFields v m pos layer file q scale) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+34097370) (atBlock 46 (b46 π) v m) (atBlock 131 (b131 π) w n) ∧
      HiddenInput v w m n pos ∧ KeptBytes m n (hiddenWrites v m pos layer file q scale) := by
  obtain ⟨a,k,normal,r,_,f⟩ := normalize fill p outer quant pr safe s
  let site := Quantization.Site.hidden
  have ptr : site.descriptor a k=memLoad m (word v 4+112) 64 := by
    change memLoad k (word a 4+112) 64=_; rw [r.sp]
    exact f.load_disj (a:=word v 4+112) (n:=64) pr.kernel.injective
      ((⟨by decide,by decide⟩ : Fits 112 8 280).read outer.stack).1 fields.ptr
  have layout : site.layout a k q scale=qLayout v m q scale := by
    change (⟨word a 4,word a 3,site.descriptor a k,q,scale,4096⟩ : Quantization.Layout)=_
    rw [r.sp,r.out,ptr]; rfl
  have spill : site.setupWrites a=callWrites (word v 4) := by change callWrites (word a 4)=_; rw [r.sp]
  have wr := f.writable ((⟨by decide,by decide⟩ : Fits 8 4 168).write p.initial.setup.addr.stack.write)
  have pre : Quantization.Setup site a k := ⟨by rw [r.sp]; simpa using f.readable ((⟨by decide,by decide⟩ : Fits 0 276 280).read outer.stack),
    by change (word a 12).setWidth 32=4096; rw [r.dim]; rfl,fun _ => r.sp.symm ▸ wr,fun h => by change Quantization.Site.hidden=.attentionOut at h; contradiction⟩
  obtain ⟨w,n,call,sp,live,h,fromSpill⟩ := Quantization.run site pre
    (layout.symm ▸ quant.space.after f fields.descriptor fields.group)
    (by rw [ptr,spill]; exact quant.descCall) (by rw [spill]; exact quant.groupCall)
    (MxcsrMasked.of_saved r.controls (Rope.maskedControl p.initial.setup.controls))
  rw [layout,spill] at h
  rw [layout,r.sp] at fromSpill
  have sz : memLoad n (word v 4+8) 32=128 := by
    change KeptBytes (memStore k (word a 4+8) ((word a 9).setWidth 32)) n _ at fromSpill
    rw [r.sp,r.width] at fromSpill
    have save := KeptBytes.store k (word v 4+8) ((128 : BitVec 64).setWidth 32)
    exact (fromSpill.load_disj (a:=word v 4+8) (n:=32) (pr.kernel.injective.of_space (f.trans save).space) wr.1 quant.afterSpill).trans
      (memLoad_memStore_kernel img.code k _ (by decide) (by decide) _ wr)
  exact ⟨w,n,(normal.trans call).mono (by change 32*costPerHead cost pos+33882858+(48+3351*(4096/64))≤_; omega),
    ⟨sp.trans r.sp,live.bx.trans r.out,live.bp.trans r.weights,sz,live.width.trans r.dim,live.r13.trans r.scoresEnd,
      live.x.trans r.x,live.r15.trans ptr,live.controls.trans r.controls⟩,f.trans h⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
