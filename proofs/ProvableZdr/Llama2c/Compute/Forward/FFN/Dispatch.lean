import ProvableZdr.Llama2c.Compute.Forward.FFN.Finish
import ProvableZdr.Llama2c.Compute.Forward.Layers

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Heads.Layer
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

structure CounterInput (v : Regs) (m : KernelData) (layer : Nat) (W : List Range) : Prop where
  initial : Layers.Counter v m layer
  offset : memLoad m (word v 4+184) 64=BitVec.ofNat 64 (layer*4096)
  stride : memLoad m (word v 4+216) 64=4096
  countKept : Projection.Outside (word v 4+176,8) W
  ptrKept : Projection.Outside (word v 4+56,8) W
  strideKept : Projection.Outside (word v 4+216,8) W
  configKept : Projection.Outside (Scores.model v m+8,4) W

structure NextLayer (v w : Regs) (m n : KernelData) (layer : Nat) : Prop where
  sp : word w 4=word v 4
  out : word w 3=normOutput v m
  stride : word w 5=memLoad m (word v 4+16) 64
  indexBase : word w 13=memLoad m (word v 4+256) 64
  descriptor : word w 15=memLoad m (word v 4+224) 64
  x : word w 14=memLoad m (word v 4+264) 64
  counter : memLoad n (word v 4+176) 64=BitVec.ofNat 64 (layer+1)
  index : word w 0=BitVec.ofNat 64 (layer+1)
  model : word w 7=Scores.model v m
  offset : word w 8=BitVec.ofNat 64 ((layer+1)*4096)
  bound : word w 9=4095
  headWidth : word w 11=128
  divisor : Value.get 128 w[26]=movsLoadSpec 32 (memLoad m (word v 4+196) 32)
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Execute the layer counter after attention and the FFN. The 32nd layer
    reaches final normalization. Earlier layers reach the next-layer setup
    with its original model pointer and exact float displacement. -/
theorem dispatchWithSpill {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale hq hs} (p : LayerInput v m pos layer file q scale)
    (quant : DownInput v m hq hs (activatedWrites v m pos layer file q scale))
    (d : DownProjection v m (downMatrix v m layer file hq hs) (downWrites v m pos layer file q scale hq hs))
    (ctr : CounterInput v m layer (layerWrites v m pos layer file q scale hq hs)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+306365331) (atBlock 46 (b46 π) v m)
        (if layer+1=32 then atBlock 188 (b188 π) w n else atBlock 152 (b152 π) w n) ∧
      NextLayer v w m n layer ∧ KeptBytes m n (layerWrites v m pos layer file q scale hq hs ++ [(word v 4+176,8)]) ∧
      SavedWord n (word v 4+112) (memLoad m (word v 4+112) 64) (layerSuffix v m layer file q scale hq hs ++ [(word v 4+176,8)]) := by
  obtain ⟨a,k,body,r,f,desc⟩ := finishWithSpill fill p quant d
  have read (i len : Nat) (fit : Fits i len 280) := fit.read p.outer.stack
  have inj := d.kernel.injective
  have model : Layers.transformer a k=Scores.model v m := by
    unfold Layers.transformer; rw [r.sp]; exact f.load_disj (a:=word v 4+56) (n:=64) inj (read 56 8 ⟨by decide,by decide⟩).1 ctr.ptrKept
  have count : Layers.Counter a k layer := by
    refine ⟨ctr.initial.range,r.sp.symm ▸ f.readable ctr.initial.frame,r.sp.symm ▸ f.writable ctr.initial.write,?_,
      model.symm ▸ f.readable ctr.initial.config,?_,?_,?_⟩
    · rw [r.sp]; exact (f.load_disj (a:=word v 4+176) (n:=64) inj (read 176 8 ⟨by decide,by decide⟩).1 ctr.countKept).trans ctr.initial.layerWord
    · rw [model]; exact (f.load_disj (a:=Scores.model v m+8) (n:=32) inj ctr.initial.config.1 ctr.configKept).trans ctr.initial.layers
    · rw [r.sp]; exact Apart.of_space' f.space ctr.initial.separateFrame
    · rw [r.sp,model]; exact Apart.of_space' f.space ctr.initial.separateConfig
  have stride : memLoad k (word a 4+216) 64=4096 := by
    rw [r.sp]; exact (f.load_disj (a:=word v 4+216) (n:=64) inj (read 216 8 ⟨by decide,by decide⟩).1 ctr.strideKept).trans ctr.stride
  obtain ⟨w,step,next,index,store⟩ := Layers.dispatch count
  have time := (body.trans step).mono (by omega : 32*costPerHead cost pos+306365321+10≤32*costPerHead cost pos+306365331)
  have df : w[22]=v[22] := by
    split at time
    · exact Basic.Direction.steps Basic.Direction.frozen RMSNorm.Root.lookup (b:=46) (body:=b46 π) rfl time
    · exact Basic.Direction.steps Basic.Direction.frozen RMSNorm.Root.lookup (b:=46) (body:=b46 π) rfl time
  rw [r.sp] at store index
  refine ⟨w,Layers.advanced a k,time,⟨(congrArg (Value.get 64) next.kept.2.1).trans r.sp,
    (congrArg (Value.get 64) next.kept.1).trans r.out,(congrArg (Value.get 64) next.kept.2.2.1).trans r.stride,
    (congrArg (Value.get 64) next.kept.2.2.2.2.1).trans r.r13,(congrArg (Value.get 64) next.kept.2.2.2.2.2.2.1).trans r.descriptor,
    (congrArg (Value.get 64) next.kept.2.2.2.2.2.1).trans r.x,
    index,next.count,next.config.trans model,?_,(congrArg (Value.get 64) next.r9).trans r.bound,
    (congrArg (Value.get 64) next.r11).trans r.headWidth,(congrArg (Value.get 128) next.divisor).trans r.divisor,
    df,next.kept.2.2.2.2.2.2.2.trans r.controls⟩,f.trans store,desc.after store⟩
  rw [next.offset,r.offset,ctr.offset,stride,Nat.add_mul,BitVec.ofNat_add]; rfl

theorem dispatch {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale hq hs} (p : LayerInput v m pos layer file q scale)
    (quant : DownInput v m hq hs (activatedWrites v m pos layer file q scale))
    (d : DownProjection v m (downMatrix v m layer file hq hs) (downWrites v m pos layer file q scale hq hs))
    (ctr : CounterInput v m layer (layerWrites v m pos layer file q scale hq hs)) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+306365331) (atBlock 46 (b46 π) v m)
        (if layer+1=32 then atBlock 188 (b188 π) w n else atBlock 152 (b152 π) w n) ∧
      NextLayer v w m n layer ∧ KeptBytes m n (layerWrites v m pos layer file q scale hq hs ++ [(word v 4+176,8)]) := by
  obtain ⟨w,n,step,live,frame,_⟩ := dispatchWithSpill fill p quant d ctr
  exact ⟨w,n,step,live,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
