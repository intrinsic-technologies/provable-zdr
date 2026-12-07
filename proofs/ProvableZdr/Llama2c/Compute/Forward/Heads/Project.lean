import ProvableZdr.Llama2c.Compute.Forward.Heads.Quantize
import ProvableZdr.Llama2c.Compute.Forward.Residuals.Attention
import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def beforeMatmul (v : Regs) (m : KernelData) (pos : Nat) (q scale : BitVec 64) :=
  writesFrom v m pos 32 0 ++ (callWrites (word v 4) ++ (qLayout v m q scale).writes)

def matrix (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Projection.Matrix :=
  ⟨.attentionOut,layer,file,q,scale,memLoad m (word v 4+112) 64,
    memLoad m (word v 4+208) 64+memLoad m (Scores.model v m+88) 64,memLoad m (Scores.model v m+152) 64,word v 4⟩

structure Projector (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) : Prop where
  cacheLayer : memLoad m (word v 4+128) 64=BitVec.ofNat 64 (layer*16777216)
  kernel : Projection.MemoryPre img.code Img.place_matmul m (matrix v m layer file q scale)
  count : memLoad m (word v 4+192) 32=4095
  inputDesc : Outside ((matrix v m layer file q scale).inputDesc,16) (beforeMatmul v m pos q scale)
  weights : Outside ((matrix v m layer file q scale).weightDesc,16) (beforeMatmul v m pos q scale)
  group : Outside (Matmul.groupSize Img.place_matmul,4) (beforeMatmul v m pos q scale)
  layerSlot : Outside (word v 4+208,8) (beforeMatmul v m pos q scale)
  boundSlot : Outside (word v 4+192,4) (beforeMatmul v m pos q scale)
  descriptor : Outside (Scores.model v m,264) (beforeMatmul v m pos q scale)
  projected : Readable m (matrix v m layer file q scale).out 16384
  x : Readable m (memLoad m (word v 4+264) 64) 16384
  write : Writable img.code m (memLoad m (word v 4+264) 64) 16384
  separate : NumDisjoint ((matrix v m layer file q scale).out,16384) (memLoad m (word v 4+264) 64,16384)
  stackApart : NumDisjoint (word v 4,196) ((matrix v m layer file q scale).out,16384)

/-- The per-head key and value selection and the output weight matrix use
    the same layer. One cache layer contains 4,096 rows of 4,096 floats. -/
theorem Projector.cacheIndex {v m pos layer file q scale} (p : Projector v m pos layer file q scale) (h : Nat) :
    Scores.rowIndex v m h=BitVec.ofNat 64 (layer*16777216+128*h) := by
  unfold Scores.rowIndex
  rw [p.cacheLayer,BitVec.ofNat_add,BitVec.add_comm]

/-- From the first attention head through all 32 heads, the linked quantize
    and matrix projection, and all 4,096 additions to the residual vector x. -/
theorem project {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos)
    (quant : Quantizer v m q scale pos) (pr : Projector v m pos layer file q scale) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+33848964) (atBlock 46 (b46 π) v m) (atBlock 179 (b179 π) w n) ∧
      word w 4=word v 4 ∧ word w 3=(matrix v m layer file q scale).out ∧ word w 14=memLoad m (word v 4+264) 64 ∧
      word w 9=128 ∧ word w 12=4096 ∧ word w 13=WeightedSum.cursor (Scores.headRow v m 31) 4 (pos+1) ∧
      word w 15=memLoad m (word v 4+112) 64 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      KeptBytes m n (beforeMatmul v m pos q scale ++
        ((matrix v m layer file q scale).writes ++ [(memLoad m (word v 4+264) 64,16384)])) := by
  obtain ⟨a,k,quantized,r,f⟩ := quantized fill p outer quant
  let site := Projection.Layer.Site.attention
  have read (off len : Nat) (fit : Fits off len 280) := fit.read outer.stack
  have layerOffset : memLoad k (word a 4+208) 64=memLoad m (word v 4+208) 64 := by
    rw [r.sp]; exact f.load_disj pr.kernel.injective (read 208 8 ⟨by decide,by decide⟩).1 pr.layerSlot
  have model (off : Nat) (fit : Fits off 8 264) :=
    pr.descriptor.field f pr.kernel.injective p.initial.model (bits:=64) fit
  have dst : memLoad k (word a 3+152) 64=memLoad m (Scores.model v m+152) 64 := by rw [r.model]; exact model 152 ⟨by decide,by decide⟩
  have weight : memLoad k (word a 3+88) 64=memLoad m (Scores.model v m+88) 64 := by rw [r.model]; exact model 88 ⟨by decide,by decide⟩
  have equal : site.matrix a k layer file q scale=matrix v m layer file q scale := by
    change (⟨_,_,_,_,_,word a 15,memLoad k (word a 4+208) 64+memLoad k (word a 3+88) 64,memLoad k (word a 3+152) 64,word a 4⟩ :
      Projection.Matrix)=matrix v m layer file q scale
    rw [r.descriptor,layerOffset,weight,dst,r.sp]; rfl
  have setup : Projection.Layer.Setup site a k := by
    refine ⟨?_,?_,?_,?_,fun h => by contradiction⟩
    · rw [r.sp]; exact f.readable (read 208 8 ⟨by decide,by decide⟩)
    · change Readable k (word a 3+152) 8; rw [r.model]; exact f.readable ((⟨by decide,by decide⟩ : Fits 152 8 264).read p.initial.model)
    · change Readable k (word a 3+88) 8; rw [r.model]; exact f.readable ((⟨by decide,by decide⟩ : Fits 88 8 264).read p.initial.model)
    · rw [r.dim]; rfl
  obtain ⟨w,n,proj,sp,bx,x,width,dim,stop,token,_,ctrl,frame⟩ := Residuals.Attention.project setup
    (equal.symm ▸ pr.kernel.after f pr.inputDesc pr.weights pr.group) r.dim
    (MxcsrMasked.of_saved r.controls (Rope.maskedControl p.initial.setup.controls))
    (by rw [r.sp]; simpa using f.readable (read 0 196 ⟨by decide,by decide⟩))
    (by rw [r.sp]; exact (f.load_disj (a:=word v 4+192) (n:=32) pr.kernel.injective (read 192 4 ⟨by decide,by decide⟩).1 pr.boundSlot).trans pr.count)
    (equal.symm ▸ f.readable pr.projected) (r.residual.symm ▸ f.readable pr.x) (r.residual.symm ▸ f.writable pr.write)
    (by rw [equal,r.residual]; exact pr.separate) (by rw [equal,r.sp]; exact pr.stackApart)
  rw [equal,r.residual] at frame
  have run := (quantized.trans proj).mono (by omega : 32*costPerHead cost pos+214520+33634444≤32*costPerHead cost pos+33848964)
  have lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
    (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  exact ⟨w,n,run,sp.trans r.sp,by rw [bx,equal],x.trans r.residual,by rw [width,r.sp,r.savedWidth]; rfl,
    dim.trans r.dim,stop.trans r.scoresEnd,token.trans r.descriptor,Basic.Direction.steps Basic.Direction.frozen lookup (b:=46) (body:=b46 π) rfl run,
    ctrl.trans r.controls,f.trans frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
