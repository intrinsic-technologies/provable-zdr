import ProvableZdr.Llama2c.Compute.Forward.FFN.Activate

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Heads.Layer
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

structure LayerInput (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) : Prop where
  heads : Input img.code π Img.place_expf v m pos
  outer : Outer v m pos
  quant : Quantizer v m q scale pos
  projection : Projector v m pos layer file q scale
  fields : Fields v m pos layer file q scale
  normalization : ScaleInput v m pos layer file q scale
  quantFields : QuantFields v m pos layer file q scale
  matrices : Matrices v m layer file q scale (hiddenWrites v m pos layer file q scale)
  activation : SwiGLU.ProductSpace v m (mat .gate v m layer file q scale) (mat .up v m layer file q scale)
  count : Projection.Outside (word v 4+248,8) (hiddenWrites v m pos layer file q scale)

def activatedWrites (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) :=
  hiddenWrites v m pos layer file q scale ++ activationFrame v (mat .gate v m layer file q scale) (mat .up v m layer file q scale)

def downLayout (v : Regs) (m : KernelData) (hq hs : BitVec 64) : Quantization.Layout :=
  ⟨word v 4,memLoad m (Scores.model v m+160) 64,memLoad m (word v 4+224) 64,hq,hs,11008⟩

def downWrites (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale hq hs : BitVec 64) :=
  activatedWrites v m pos layer file q scale ++ (callWrites (word v 4) ++ (downLayout v m hq hs).writes)

def downSuffix (v : Regs) (m : KernelData) (layer : Nat) (file q s hq hs : BitVec 64) :=
  activatedSuffix v m layer file q s ++ (callWrites (word v 4) ++ (downLayout v m hq hs).writes)

structure DownInput (v : Regs) (m : KernelData) (hq hs : BitVec 64) (W : List Range) : Prop where
  space : Quantization.Space img.code Img.place_quantize m (downLayout v m hq hs)
  ptr : Projection.Outside (word v 4+224,8) W
  count : Projection.Outside (word v 4+272,4) W
  desc : Projection.Outside ((downLayout v m hq hs).descriptor,16) W
  group : Projection.Outside (Quantize.groupSize Img.place_quantize,4) W
  descCall : Projection.Outside ((downLayout v m hq hs).descriptor,16) (callWrites (word v 4))
  groupCall : Projection.Outside (Quantize.groupSize Img.place_quantize,4) (callWrites (word v 4))
  saved : Projection.Outside (word v 4+8,4) ([(word v 4-8,8)] ++ (downLayout v m hq hs).writes)

structure DownReady (v w : Regs) (m n : KernelData) : Prop where
  sp : word w 4=word v 4
  gate : word w 5=memLoad m (Scores.model v m+160) 64
  saved : memLoad n (word v 4+8) 32=128
  dim : word w 12=4096
  hidden : word w 13=11008
  x : word w 14=memLoad m (word v 4+264) 64
  descriptor : word w 15=memLoad m (word v 4+224) 64
  controls : savedControls w=savedControls v

/-- Quantize all 11,008 SwiGLU outputs with the hidden-width Q8 descriptor.
    After the linked return, R13 contains 11,008 and the saved head width is 128. -/
theorem downInputWithSpill {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale hq hs} (p : LayerInput v m pos layer file q scale)
    (d : DownInput v m hq hs (activatedWrites v m pos layer file q scale)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+216107801) (atBlock 46 (b46 π) v m) (atBlock 139 (b139 π) w n) ∧
      DownReady v w m n ∧ KeptBytes m n (downWrites v m pos layer file q scale hq hs) ∧
      SavedWord n (word v 4+112) (memLoad m (word v 4+112) 64) (downSuffix v m layer file q scale hq hs) := by
  obtain ⟨a,k,act,r,f,desc⟩ := activateWithSpill fill p.heads p.outer p.quant p.projection p.fields p.normalization p.quantFields
    p.matrices p.activation p.count
  let site := Quantization.Site.down
  have read (i n : Nat) (fit : Fits i n 280) := fit.read p.outer.stack
  have ptr : site.descriptor a k=memLoad m (word v 4+224) 64 := by
    change memLoad k (word a 4+224) 64=_; rw [r.sp]
    exact f.load_disj (a:=word v 4+224) (n:=64) p.projection.kernel.injective (read 224 8 ⟨by decide,by decide⟩).1 d.ptr
  have hidden : site.lengthArg a k=11008 := by
    change memLoad k (word a 4+272) 32=_; rw [r.sp]
    exact (f.load_disj (a:=word v 4+272) (n:=32) p.projection.kernel.injective (read 272 4 ⟨by decide,by decide⟩).1 d.count).trans p.matrices.count
  have layout : site.layout a k hq hs=downLayout v m hq hs := by
    change (⟨word a 4,word a 5,site.descriptor a k,hq,hs,11008⟩ : Quantization.Layout)=_
    rw [r.sp,r.gate,ptr]; rfl
  have spill : site.setupWrites a=callWrites (word v 4) := by change callWrites (word a 4)=_; rw [r.sp]
  have wr := f.writable ((⟨by decide,by decide⟩ : Fits 8 4 168).write p.heads.initial.setup.addr.stack.write)
  have pre : Quantization.Setup site a k := ⟨by rw [r.sp]; simpa using f.readable (read 0 276 ⟨by decide,by decide⟩),hidden,
    fun _ => r.sp.symm ▸ wr,fun h => by change Quantization.Site.down=.attentionOut at h; contradiction⟩
  obtain ⟨w,n,call,sp,live,h,after⟩ := Quantization.run site pre (layout.symm ▸ d.space.after f d.desc d.group)
    (by rw [ptr,spill]; exact d.descCall) (by rw [spill]; exact d.groupCall)
    (MxcsrMasked.of_saved r.controls (Rope.maskedControl p.heads.initial.setup.controls))
  rw [layout,spill] at h
  rw [layout,r.sp] at after
  have sz : memLoad n (word v 4+8) 32=128 := by
    change KeptBytes (memStore k (word a 4+8) ((word a 9).setWidth 32)) n _ at after
    rw [r.sp,r.width] at after
    have save := KeptBytes.store k (word v 4+8) (128 : BitVec 32)
    exact (after.load_disj (a:=word v 4+8) (n:=32) (p.projection.kernel.injective.of_space (f.trans save).space) wr.1 d.saved).trans
      (memLoad_memStore_kernel img.code k _ (by decide) (by decide) _ wr)
  have len : word w 13=11008 := by
    change word w 13=(11008 : BitVec 32).setWidth 64
    exact live.r13.trans (congrArg (BitVec.setWidth 64) hidden)
  exact ⟨w,n,(act.trans call).mono (by change 32*costPerHead cost pos+215531381+(48+3351*(11008/64))≤_; omega),
    ⟨sp.trans r.sp,live.bp.trans r.gate,sz,live.width.trans r.dim,len,live.x.trans r.x,live.r15.trans ptr,live.controls.trans r.controls⟩,
    f.trans h,desc.after h⟩

theorem downInput {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale hq hs} (p : LayerInput v m pos layer file q scale)
    (d : DownInput v m hq hs (activatedWrites v m pos layer file q scale)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+216107801) (atBlock 46 (b46 π) v m) (atBlock 139 (b139 π) w n) ∧
      DownReady v w m n ∧ KeptBytes m n (downWrites v m pos layer file q scale hq hs) := by
  obtain ⟨w,n,step,live,frame,_⟩ := downInputWithSpill fill p d
  exact ⟨w,n,step,live,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
