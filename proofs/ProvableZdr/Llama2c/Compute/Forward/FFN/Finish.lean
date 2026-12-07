import ProvableZdr.Llama2c.Compute.Forward.FFN.DownInput
import ProvableZdr.Llama2c.Compute.Forward.Residuals.Down

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Heads.Layer
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
private abbrev site := Projection.Layer.Site.down

def downMatrix (v : Regs) (m : KernelData) (layer : Nat) (file hq hs : BitVec 64) : Projection.Matrix :=
  ⟨.down,layer,file,hq,hs,memLoad m (word v 4+224) 64,memLoad m (word v 4+208) 64+memLoad m (Scores.model v m+104) 64,
    normOutput v m,word v 4⟩

def downSlots : List (Nat × Nat) := [(56,64),(208,64),(92,32),(192,32),(16,64),(184,64),(256,64),(196,32)]

structure DownProjection (v : Regs) (m : KernelData) (l : Projection.Matrix) (W : List Range) : Prop where
  kernel : Projection.MemoryPre img.code Img.place_matmul m l
  desc : Outside (l.inputDesc,16) W
  weight : Outside (l.weightDesc,16) W
  group : Outside (Matmul.groupSize Img.place_matmul,4) W
  model : Outside (Scores.model v m,264) W
  slots : ∀ i bits, (i,bits) ∈ downSlots → Outside (word v 4+BitVec.ofNat 64 i,bits/8) W
  dim : memLoad m (word v 4+92) 32=4096
  output : Readable m l.out 16384
  apart : NumDisjoint (l.out,16384) (memLoad m (word v 4+264) 64,16384)
  caller : NumDisjoint (word v 4,264) (l.out,16384)
  widthApart : Apart m (word v 4+92) 4 (memLoad m (word v 4+264) 64) 16384

structure LayerEnd (v w : Regs) (m : KernelData) : Prop where
  sp : word w 4=word v 4
  out : word w 3=normOutput v m
  stride : word w 5=memLoad m (word v 4+16) 64
  offset : word w 8=memLoad m (word v 4+184) 64
  bound : word w 9=4095
  headWidth : word w 11=128
  dim : word w 12=4096
  r13 : word w 13=memLoad m (word v 4+256) 64
  x : word w 14=memLoad m (word v 4+264) 64
  descriptor : word w 15=memLoad m (word v 4+224) 64
  divisor : Value.get 128 w[26]=movsLoadSpec 32 (memLoad m (word v 4+196) 32)
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

def layerWrites (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale hq hs : BitVec 64) :=
  downWrites v m pos layer file q scale hq hs ++
    ((downMatrix v m layer file hq hs).writes ++ [(memLoad m (word v 4+264) 64,16384)])

def layerSuffix (v : Regs) (m : KernelData) (layer : Nat) (file q s hq hs : BitVec 64) :=
  downSuffix v m layer file q s hq hs ++ ((downMatrix v m layer file hq hs).writes ++ [(memLoad m (word v 4+264) 64,16384)])

/-- Execute one release layer from its first attention head to the layer counter.
    The FFN down projection consumes all 11,008 hidden inputs, writes 4,096
    outputs and adds them at the residual address saved before attention. -/
theorem finishWithSpill {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale hq hs} (p : LayerInput v m pos layer file q scale)
    (quant : DownInput v m hq hs (activatedWrites v m pos layer file q scale))
    (d : DownProjection v m (downMatrix v m layer file hq hs) (downWrites v m pos layer file q scale hq hs)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+306365321) (atBlock 46 (b46 π) v m) (atBlock 151 (b151 π) w n) ∧
      LayerEnd v w m ∧ KeptBytes m n (layerWrites v m pos layer file q scale hq hs) ∧
      SavedWord n (word v 4+112) (memLoad m (word v 4+112) 64) (layerSuffix v m layer file q scale hq hs) := by
  obtain ⟨a,k,work,r,f,desc⟩ := downInputWithSpill fill p quant
  have read (i len : Nat) (fit : Fits i len 280) := fit.read p.outer.stack
  have saved (i bits : Nat) (mem : (i,bits) ∈ downSlots) (fit : Fits i (bits/8) 280) :
      memLoad k (word a 4+BitVec.ofNat 64 i) bits=memLoad m (word v 4+BitVec.ofNat 64 i) bits := by
    rw [r.sp]; exact f.load_disj d.kernel.injective (read i _ fit).1 (d.slots i bits mem)
  have base : site.transformer a k=Scores.model v m := saved 56 64 (by decide) ⟨by decide,by decide⟩
  have off : memLoad k (word a 4+208) 64=memLoad m (word v 4+208) 64 := saved 208 64 (by decide) ⟨by decide,by decide⟩
  have fields (i : Nat) (fit : Fits i 8 264) :=
    d.model.field f d.kernel.injective p.heads.initial.model (bits:=64) fit
  have eq : site.matrix a k layer file hq hs=downMatrix v m layer file hq hs := by
    change (⟨_,_,_,_,_,word a 15,memLoad k (word a 4+208) 64+memLoad k (site.transformer a k+104) 64,
      memLoad k (site.transformer a k+144) 64,word a 4⟩ : Projection.Matrix)=_
    rw [r.descriptor,off,base,r.sp,show memLoad k (Scores.model v m+104) 64=_ from fields 104 ⟨by decide,by decide⟩,
      show memLoad k (Scores.model v m+144) 64=_ from fields 144 ⟨by decide,by decide⟩]; rfl
  have setup : Projection.Layer.Setup site a k := by
    refine ⟨r.sp.symm ▸ f.readable (read 208 8 ⟨by decide,by decide⟩),?_,?_,?_,?_⟩
    · change Readable k (site.transformer a k+144) 8; rw [base]; exact f.readable ((⟨by decide,by decide⟩ : Fits 144 8 264).read p.heads.initial.model)
    · change Readable k (site.transformer a k+104) 8; rw [base]; exact f.readable ((⟨by decide,by decide⟩ : Fits 104 8 264).read p.heads.initial.model)
    · rw [r.dim]; rfl
    · intro _; refine ⟨r.sp.symm ▸ f.readable (read 56 8 ⟨by decide,by decide⟩),?_⟩; rw [r.hidden]; rfl
  obtain ⟨b,w,n,down,sp,call,reload,write⟩ := Residuals.Down.project setup
    (eq.symm ▸ d.kernel.after f d.desc d.weight d.group) r.dim
    (MxcsrMasked.of_saved r.controls (Rope.maskedControl p.heads.initial.setup.controls))
    (by rw [r.sp]; simpa using f.readable (read 0 264 ⟨by decide,by decide⟩))
    ((saved 92 32 (by decide) ⟨by decide,by decide⟩).trans d.dim)
    ((saved 192 32 (by decide) ⟨by decide,by decide⟩).trans p.projection.count)
    (eq.symm ▸ f.readable d.output) (r.x.symm ▸ f.readable p.projection.x) (r.x.symm ▸ f.writable p.projection.write)
    (by rw [eq,r.x]; exact d.apart) (by rw [eq,r.sp]; exact d.caller)
    (by rw [r.sp,r.x]; exact Apart.of_space' f.space d.widthApart)
  rw [eq,r.x] at write
  have reg (i bits : Nat) (h : (i,bits) ∈ downSlots) (fit : Fits i (bits/8) 280) :
      memLoad k (word b 4+BitVec.ofNat 64 i) bits=memLoad m (word v 4+BitVec.ofNat 64 i) bits := by rw [sp]; exact saved i bits h fit
  have width : memLoad k (word b 4+8) 32=128 := by rw [sp,r.sp]; exact r.saved
  have total := (work.trans down).mono (by omega : 32*costPerHead cost pos+216107801+90257520≤32*costPerHead cost pos+306365321)
  refine ⟨w,n,total,⟨reload.sp.trans (sp.trans r.sp),?_,reload.bp.trans (reg 16 64 (by decide) ⟨by decide,by decide⟩),
    reload.r8.trans (reg 184 64 (by decide) ⟨by decide,by decide⟩),reload.r9,?_,(congrArg (Value.get 64) reload.r12).trans (call.r12.trans r.dim),
    reload.r13.trans (reg 256 64 (by decide) ⟨by decide,by decide⟩),reload.x.trans (call.r14.trans r.x),
    (congrArg (Value.get 64) reload.r15).trans (call.r15.trans r.descriptor),?_,
    Basic.Direction.steps Basic.Direction.frozen RMSNorm.Root.lookup (b:=46) (body:=b46 π) rfl total,reload.controls.trans (call.controls.trans r.controls)⟩,f.trans write,desc.after write⟩
  · rw [reload.output,call.output,eq]; rfl
  · rw [reload.r11,width]; rfl
  · exact reload.divisor.trans (congrArg (movsLoadSpec 32) (reg 196 32 (by decide) ⟨by decide,by decide⟩))

theorem finish {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale hq hs} (p : LayerInput v m pos layer file q scale)
    (quant : DownInput v m hq hs (activatedWrites v m pos layer file q scale))
    (d : DownProjection v m (downMatrix v m layer file hq hs) (downWrites v m pos layer file q scale hq hs)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+306365321) (atBlock 46 (b46 π) v m) (atBlock 151 (b151 π) w n) ∧
      LayerEnd v w m ∧ KeptBytes m n (layerWrites v m pos layer file q scale hq hs) := by
  obtain ⟨w,n,step,live,frame,_⟩ := finishWithSpill fill p quant d
  exact ⟨w,n,step,live,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
