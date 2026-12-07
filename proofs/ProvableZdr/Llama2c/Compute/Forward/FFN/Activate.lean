import ProvableZdr.Llama2c.Compute.Forward.FFN.Matrices
import ProvableZdr.Llama2c.Compute.Forward.SwiGLU.Product

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Heads.Layer
open Projection (Hidden.Site)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def activationFrame (v : Regs) (g u : Projection.Matrix) :=
  SwiGLU.projectionWrites v g u ++ SwiGLU.activationWrites (word v 4) g.out

def activatedSuffix (v : Regs) (m : KernelData) (layer : Nat) (file q s : BitVec 64) :=
  (mat .up v m layer file q s).writes ++ SwiGLU.activationWrites (word v 4) (mat .gate v m layer file q s).out

structure Products (v w : Regs) (m : KernelData) : Prop where
  sp : word w 4=word v 4
  gate : word w 5=memLoad m (Scores.model v m+160) 64
  stop : word w 15=SwiGLU.cell (memLoad m (Scores.model v m+160) 64) 11008
  r13 : word w 13=128
  width : (word w 9).setWidth 32=128
  dim : word w 12=4096
  x : word w 14=memLoad m (word v 4+264) 64
  controls : savedControls w=savedControls v

/-- After the 32 heads, project and normalize the attention residual, quantize
    it, and run the gate and up matrices and all 11,008 linked expf iterations.
    The FFN down quantizer receives the first hidden buffer and saved width. -/
theorem activateWithSpill {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos)
    (quant : Quantizer v m q scale pos) (pr : Projector v m pos layer file q scale) (safe : Fields v m pos layer file q scale)
    (s : ScaleInput v m pos layer file q scale) (fields : QuantFields v m pos layer file q scale)
    (matrices : Matrices v m layer file q scale (hiddenWrites v m pos layer file q scale))
    (act : SwiGLU.ProductSpace v m (mat .gate v m layer file q scale) (mat .up v m layer file q scale))
    (count : Projection.Outside (word v 4+248,8) (hiddenWrites v m pos layer file q scale)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+215531381) (atBlock 46 (b46 π) v m) (atBlock 138 (b138 π) w n) ∧
      Products v w m ∧ KeptBytes m n (hiddenWrites v m pos layer file q scale ++
        activationFrame v (mat .gate v m layer file q scale) (mat .up v m layer file q scale)) ∧
      SavedWord n (word v 4+112) (memLoad m (word v 4+112) 64) (activatedSuffix v m layer file q scale) := by
  obtain ⟨a,k,norm,r,f⟩ := quantize fill p outer quant pr safe s fields
  let g := mat .gate v m layer file q scale
  let u := mat .up v m layer file q scale
  obtain ⟨pair,gate,up⟩ := matrices.ready r f outer.stack p.initial.model
    ((⟨by decide,by decide⟩ : Fits 112 8 168).write p.initial.setup.addr.stack.write)
  have writes : SwiGLU.projectionWrites a g u=SwiGLU.projectionWrites v g u := by
    change (gateFrame (word a 4) g ++ u.writes)=_; rw [r.sp]; rfl
  have saved : memLoad k (word a 4+8) 32=128 := by rw [r.sp]; exact r.savedWidth
  have room : SwiGLU.ProductSpace a k g u := by
    refine ⟨r.sp.symm ▸ act.calls.kept f,?_,?_,?_,f.readable act.one,r.sp.symm ▸ f.writable act.stack,
      f.readable act.first,f.readable act.second,?_⟩
    · rw [r.sp]; exact (f.load_disj (a:=word v 4+248) (n:=64) pr.kernel.injective
        ((⟨by decide,by decide⟩ : Fits 248 8 280).read outer.stack).1 count).trans act.count
    · rw [r.sp,writes]; exact act.countKept
    · rw [r.sp,writes]; exact act.savedKept
    · rw [r.sp]; exact fun b hb => Apart.of_space' f.space (act.separated b hb)
  obtain ⟨w,n,phase,sp,bp,stop,r13,width,dim,x,ctrl,frame,desc⟩ := SwiGLU.productWithSpill pair (gate.symm ▸ up.symm ▸ room)
    (MxcsrMasked.of_saved r.controls (Rope.maskedControl p.initial.setup.controls))
  rw [gate] at bp stop
  rw [saved] at r13 width
  rw [gate,up,r.sp,r.descriptor] at desc
  rw [gate,up] at frame
  change KeptBytes k n (SwiGLU.projectionWrites a g u ++ SwiGLU.activationWrites (word a 4) g.out) at frame
  rw [writes,r.sp] at frame
  exact ⟨w,n,(norm.trans phase).mono (by omega),⟨sp.trans r.sp,bp,stop,r13,width,dim.trans r.dim,x.trans r.x,
    ctrl.trans r.controls⟩,f.trans frame,desc⟩

theorem activate {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos)
    (quant : Quantizer v m q scale pos) (pr : Projector v m pos layer file q scale) (safe : Fields v m pos layer file q scale)
    (s : ScaleInput v m pos layer file q scale) (fields : QuantFields v m pos layer file q scale)
    (matrices : Matrices v m layer file q scale (hiddenWrites v m pos layer file q scale))
    (act : SwiGLU.ProductSpace v m (mat .gate v m layer file q scale) (mat .up v m layer file q scale))
    (count : Projection.Outside (word v 4+248,8) (hiddenWrites v m pos layer file q scale)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+215531381) (atBlock 46 (b46 π) v m) (atBlock 138 (b138 π) w n) ∧
      Products v w m ∧ KeptBytes m n (hiddenWrites v m pos layer file q scale ++
        activationFrame v (mat .gate v m layer file q scale) (mat .up v m layer file q scale)) := by
  obtain ⟨w,n,step,live,frame,_⟩ := activateWithSpill fill p outer quant pr safe s fields matrices act count
  exact ⟨w,n,step,live,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
