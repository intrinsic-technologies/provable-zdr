import ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming.Rest
import ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming.Reference

namespace ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open AttentionNorm
open Scores (atBlock)
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def runWrites (v : Regs) (m : KernelData) (layer pos : Nat) (file q s hq hs : BitVec 64) :=
  toHeadWrites v m layer pos file q s ++
    (layerWrites v (reference v m layer) pos layer file q s hq hs ++ [(word v 4+176,8)])

structure Layout (v : Regs) (m : KernelData) (layer pos : Nat) (file q s hq hs : BitVec 64) : Prop where
  body : Body v (reference v m layer) pos layer file q s hq hs
  protect : Protect v (reference v m layer) layer file q s hq hs (slotWrites v layer ++ toHeadWrites v m layer pos file q s)
  keep : ∀ i bits, (i,bits)∈stable → Outside (word v 4+BitVec.ofNat 64 i,bits/8) (toHeadWrites v m layer pos file q s)
  apart : Apart m (Scores.model v m) 264 (word v 4) 280
  descriptor : Outside (word v 4+112,8) (layerSuffix v (reference v m layer) layer file q s hq hs ++ [(word v 4+176,8)])

structure Done (v w : Regs) (m n : KernelData) (layer : Nat) : Prop where
  sp : word w 4=word v 4
  out : word w 3=memLoad m (Scores.model v m+144) 64
  stride : word w 5=word v 5
  pos : word w 13=word v 13
  inputDescriptor : memLoad n (word v 4+112) 64=memLoad m (word v 4+112) 64
  hidden : word w 15=memLoad m (word v 4+224) 64
  residual : word w 14=word v 14
  counter : memLoad n (word v 4+176) 64=BitVec.ofNat 64 (layer+1)
  eax : word w 0=BitVec.ofNat 64 (layer+1)
  model : word w 7=Scores.model v m
  offset : word w 8=BitVec.ofNat 64 ((layer+1)*4096)
  bound : word w 9=4095
  width : word w 11=128
  divisor : Value.get 128 w[26]=movsLoadSpec 32 (scalar v)
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

theorem finish {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {start budget v a m k layer pos file q s hq hs} (h : QKV.HeadInputs (queryArgs v m) a m k layer pos)
    (rows : RowsFrom start budget v a m k layer pos file q s) (u : QuantInput v m pos q s)
    (hl : HeadLayout v m layer pos file q s) (d : Heads.Data v m layer pos file q s)
    (layout : Layout v m layer pos file q s hq hs) (f : KeptBytes m k (toHeadWrites v m layer pos file q s))
    (ctrl : Rope.Powf.DefaultControl v) :
    ∃ w n, StepsLe img (32*Heads.Layer.costPerHead cost pos+306365331) (atBlock 46 (b46 π) a k)
        (if layer+1=32 then atBlock 188 (b188 π) w n else atBlock 152 (b152 π) w n) ∧
      Done v w m n layer ∧ KeptBytes k n (layerWrites v (reference v m layer) pos layer file q s hq hs ++ [(word v 4+176,8)]) := by
  obtain ⟨head,outer,fields⟩ := Heads.fromCache h rows u hl d f ctrl
  have view := atHead h fields f hl layout.keep layout.apart
  have body := layout.body.after view (referenceFrame f) layout.protect
  obtain ⟨w,n,rest,r,g,spill⟩ := FFN.dispatchWithSpill fill (body.layerInput head outer) body.down body.downProjection body.counter
  have sp := view.sp
  have sp0 : word (queryArgs v m) 4=word v 4 := by simp [word,queryArgs]
  have mo : QKV.model (queryArgs v m) m=Scores.model v m := by unfold QKV.model Scores.model; rw [sp0]
  have x : memLoad k (word a 4+264) 64=word v 14 := by rw [h.sp,h.residual]; simp [word,queryArgs]
  have hidden : memLoad k (word a 4+224) 64=memLoad m (word v 4+224) 64 := by
    rw [sp]; exact f.load_disj hl.cache.buffers.origin.injective (u.stack.readAt 224 8 (by decide) (by decide)).1
      (layout.keep 224 64 (by decide))
  rw [view.suffix,sp] at spill
  have ptr : memLoad k (word v 4+112) 64=memLoad m (word v 4+112) 64 := by
    have desc : word (queryArgs v m) 5=memLoad m (word v 4+112) 64 := by simp [word,queryArgs] <;> rfl
    have equal := h.desc.trans desc
    rw [sp0] at equal
    exact equal
  have tail := congrArg (fun z : BitVec 64 => ([(z+176,8)] : List Range)) sp
  have same := congr (congrArg List.append (view.layer pos layer file q s hq hs)) tail
  have frame := Eq.mp (congrArg (KeptBytes k n) same) g
  exact ⟨w,n,rest,⟨r.sp.trans sp,r.out.trans ((h.fields 144 64 ⟨by decide,by decide⟩).trans (by rw [mo]; rfl)),
    r.stride.trans (sp.symm ▸ fields.stride),r.indexBase.trans (sp.symm ▸ fields.position),
    (spill.load layout.descriptor).trans ptr,r.descriptor.trans hidden,r.x.trans x,sp ▸ r.counter,r.index,r.model.trans (h.model.trans mo),r.offset,r.bound,r.headWidth,
    r.divisor.trans (congrArg (movsLoadSpec 32) (sp.symm ▸ fields.divisor)),
    by simpa [queryArgs] using r.df.trans h.df,by simpa [savedControls,queryArgs] using r.controls.trans h.controls⟩,frame⟩

/-- All instructions of a release layer from the first RMSnorm scan through
    the second residual and counter branch. Every hypothesis is on the incoming
    registers or a store calculated directly from them. -/
theorem layer {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m layer pos file q s hq hs} (p : AttentionNorm.Input v m) (u : QuantInput v m pos q s)
    (hl : HeadLayout v m layer pos file q s) (weights : LayerWeights v m layer) (d : Heads.Data v m layer pos file q s)
    (layout : Layout v m layer pos file q s hq hs) (ctrl : Rope.Powf.DefaultControl v) :
    ∃ w n, StepsLe img (408194844+32*Heads.Layer.costPerHead cost pos) (atBlock 7 (b7 π) v m)
        (if layer+1=32 then atBlock 188 (b188 π) w n else atBlock 152 (b152 π) w n) ∧
      Done v w m n layer ∧ KeptBytes m n (runWrites v m layer pos file q s hq hs) := by
  obtain ⟨a,k,pre,h,rows,f⟩ := toHeads p u hl weights ctrl
  obtain ⟨w,n,rest,r,g⟩ := finish fill h rows u hl d layout f ctrl
  exact ⟨w,n,(pre.trans rest).mono (by omega),r,f.trans g⟩

theorem next {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m layer pos file q s hq hs} (start : NextInput v m) (p : AttentionNorm.Input (layerArgs v m) (Layers.saveLayer v m))
    (u : QuantInput (layerArgs v m) (Layers.saveLayer v m) pos q s) (hl : HeadLayout (layerArgs v m) (Layers.saveLayer v m) layer pos file q s)
    (d : Heads.Data (layerArgs v m) (Layers.saveLayer v m) layer pos file q s)
    (layout : Layout (layerArgs v m) (Layers.saveLayer v m) layer pos file q s hq hs)
    (model : word v 7=QKV.model v m) (index : word v 8=BitVec.ofNat 64 (layer*4096)) (ctrl : Rope.Powf.DefaultControl v) :
    let a := layerArgs v m; let k := Layers.saveLayer v m
    ∃ w n, StepsLe img (408194852+32*Heads.Layer.costPerHead cost pos) (atBlock 152 (b152 π) v m)
        (if layer+1=32 then atBlock 188 (b188 π) w n else atBlock 152 (b152 π) w n) ∧ Done a w k n layer ∧
      KeptBytes k n (runWrites a k layer pos file q s hq hs) ∧
      KeptBytes m n ([(word v 4+44,4)] ++ runWrites a k layer pos file q s hq hs) := by
  obtain ⟨a,k,pre,h,rows,f,_⟩ := nextHeads start p u hl model index ctrl
  obtain ⟨w,n,rest,r,g⟩ := finish fill h rows u hl d layout f (by simpa [Rope.Powf.DefaultControl,layerArgs] using ctrl)
  have save : KeptBytes m (Layers.saveLayer v m) [(word v 4+44,4)] := KeptBytes.store ..
  exact ⟨w,n,(pre.trans rest).mono (by omega),r,f.trans g,save.trans (f.trans g)⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
