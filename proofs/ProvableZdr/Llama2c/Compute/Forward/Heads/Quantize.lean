import ProvableZdr.Llama2c.Compute.Forward.Heads.Handoff
import ProvableZdr.Llama2c.Compute.Forward.Quantization.Sites

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def qLayout (v : Regs) (m : KernelData) (q scales : BitVec 64) : Quantization.Layout :=
  ⟨word v 4,memLoad m (Scores.model v m+144) 64,memLoad m (word v 4+112) 64,q,scales,4096⟩

def callWrites (sp : BitVec 64) : List Range := [(sp+8,4),(sp-8,8)]

structure Quantizer (v : Regs) (m : KernelData) (q scales : BitVec 64) (pos : Nat) : Prop where
  space : Quantization.Space img.code Img.place_quantize m (qLayout v m q scales)
  desc : Projection.Outside ((qLayout v m q scales).descriptor,16) (writesFrom v m pos 32 0)
  group : Projection.Outside (Quantize.groupSize Img.place_quantize,4) (writesFrom v m pos 32 0)
  descCall : Projection.Outside ((qLayout v m q scales).descriptor,16) (callWrites (word v 4))
  groupCall : Projection.Outside (Quantize.groupSize Img.place_quantize,4) (callWrites (word v 4))

  afterSpill : Projection.Outside (word v 4+8,4) ([(word v 4-8,8)] ++ (qLayout v m q scales).writes)

structure Quantized (v w : Regs) (m n : KernelData) (pos : Nat) : Prop where
  model : word w 3=Scores.model v m
  sp : word w 4=word v 4
  dim : word w 12=4096
  scoresEnd : word w 13=WeightedSum.cursor (Scores.headRow v m 31) 4 (pos+1)
  residual : word w 14=memLoad m (word v 4+264) 64
  descriptor : word w 15=memLoad m (word v 4+112) 64
  controls : savedControls w=savedControls v
  savedWidth : memLoad n (word v 4+8) 32=128

/-- Quantize the complete attention output vector and return to the
    output-projection matmul at block 100. All inputs refer to block 46. -/
theorem quantized {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos q scales} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos)
    (mem : Quantizer v m q scales pos) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+214520) (atBlock 46 (b46 π) v m) (atBlock 100 (b100 π) w n) ∧
      Quantized v w m n pos ∧ KeptBytes m n (writesFrom v m pos 32 0 ++
        (callWrites (word v 4) ++ (qLayout v m q scales).writes)) := by
  obtain ⟨a,k,heads,r,f,t,state⟩ := handoff fill p outer
  let site := Quantization.Site.attentionOut
  have desc : site.descriptor a k=memLoad m (word v 4+112) 64 := by
    change memLoad k (word a 4+112) 64=_
    rw [r.sp]; exact state.stack 112 64 ⟨by decide,by decide⟩ (by decide)
  have src : site.input a k=memLoad m (Scores.model v m+144) 64 := by
    change memLoad k (word a 3+144) 64=_
    rw [r.model]; exact state.model 144 64 ⟨by decide,by decide⟩
  have layout : site.layout a k q scales=qLayout v m q scales := by
    simp only [Quantization.Site.layout,qLayout,r.sp,src,desc]; rfl
  have spill : site.setupWrites a=callWrites (word v 4) := by change callWrites (word a 4)=_; rw [r.sp]
  have h : Quantization.Setup site a k := by
    constructor
    · rw [r.sp]; simpa using f.readable ((⟨by decide,by decide⟩ : Fits 0 276 280).read outer.stack)
    · change (word a 12).setWidth 32=4096; rw [r.dim]; rfl
    · intro _; rw [r.sp]; exact f.writable ((⟨by decide,by decide⟩ : Fits 8 4 168).write p.initial.setup.addr.stack.write)
    · intro _; rw [r.model]; exact f.readable ((⟨by decide,by decide⟩ : Fits 144 8 264).read p.initial.model)
  obtain ⟨w,n,call,sp,live,frame,fromSpill⟩ := Quantization.run site h (layout.symm ▸ mem.space.after f mem.desc mem.group)
    (by rw [desc,spill]; exact mem.descCall) (by rw [spill]; exact mem.groupCall)
    (MxcsrMasked.of_saved r.controls (Rope.maskedControl p.initial.setup.controls))
  rw [layout,spill] at frame
  rw [layout,r.sp] at fromSpill
  have wr : Writable img.code k (word v 4+8) 4 := f.writable ((⟨by decide,by decide⟩ : Fits 8 4 168).write p.initial.setup.addr.stack.write)
  have saved : memLoad n (word v 4+8) 32=128 := by
    change KeptBytes (memStore k (word a 4+8) ((word a 9).setWidth 32)) n _ at fromSpill
    rw [r.sp,r.width] at fromSpill
    have one := KeptBytes.store k (word v 4+8) ((128 : BitVec 64).setWidth 32)
    exact (fromSpill.load_disj (a:=word v 4+8) (n:=32) (p.initial.setup.addr.stack.injective.of_space (f.trans one).space) wr.1 mem.afterSpill).trans
      (memLoad_memStore_kernel img.code k _ (by decide) (by decide) _ wr)
  exact ⟨w,n,(heads.trans call).mono (by change 32*costPerHead cost pos+8+(48+3351*(4096/64))≤32*costPerHead cost pos+214520; omega),
    ⟨live.bx.trans r.model,sp.trans r.sp,live.width.trans r.dim,live.r13.trans r.scoresEnd,
      live.x.trans r.residual,live.r15.trans desc,live.controls.trans r.controls,saved⟩,f.trans frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
