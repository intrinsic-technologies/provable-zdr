import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.NextLayer
import ProvableZdr.Llama2c.Compute.Forward.QKV.ResumeCache

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open RMSNorm.Root (π)
open Scores (atBlock)
private noncomputable abbrev img := Img.image
set_option maxRecDepth 18000

/-- The descriptor and dimension that the block-27 call returns in RBP and
    R12. The other inputs are observed relative to the original stack. -/
def queryArgs (v : Regs) (m : KernelData) : Regs :=
  (v.set 5 ⟨64,memLoad m (word v 4+112) 64⟩).set 12 ⟨64,4096⟩

def beforeWrites (v : Regs) (m : KernelData) (pos : Nat) (q s : BitVec 64) :=
  preparedWrites v pos ++ (setupWrites (word v 4) ++ (quantLayout v m q s).writes)

def toHeadWrites (v : Regs) (m : KernelData) (layer pos : Nat) (file q s : BitVec 64) :=
  beforeWrites v m pos q s ++ QKV.toHeadsWrites (queryArgs v m) m layer pos file q s

structure HeadLayout (v : Regs) (m : KernelData) (layer pos : Nat) (file q s : BitVec 64) : Prop where
  projection : QKV.Before (queryArgs v m) m layer pos file q s
  cache : QKV.CacheInput (queryArgs v m) m layer pos file q s
  apart : QKV.Across (queryArgs v m) m layer file q s (beforeWrites v m pos q s)

/-- Operands of the packed RMSnorm at the same transformer and layer as QKV. -/
structure LayerWeights (v : Regs) (m : KernelData) (layer : Nat) : Prop where
  base : word v 12=memLoad m (QKV.model v m+48) 64
  index : word v 8=BitVec.ofNat 64 (layer*4096)
  displacement : word v 10=BitVec.ofNat 64 (layer*16384)

theorem LayerWeights.row {v m layer} (w : LayerWeights v m layer) :
    word v 12+word v 10=memLoad m (QKV.model v m+48) 64+BitVec.ofNat 64 (layer*16384) := by rw [w.base,w.displacement]

theorem branchWeights {v m pos q s layer} (start : NextInput v m)
    (u : QuantInput (layerArgs v m) (Layers.saveLayer v m) pos q s)
    (model : word v 7=QKV.model v m) (index : word v 8=BitVec.ofNat 64 (layer*4096)) :
    LayerWeights (layerArgs v m) (Layers.saveLayer v m) layer := by
  have sp : word (layerArgs v m) 4=word v 4 := by simp [word,layerArgs]
  have save : KeptBytes m (Layers.saveLayer v m) [(word v 4+44,4)] := KeptBytes.store ..
  have stack : Musl.Fmt.Region m (word v 4) 276 := sp ▸ u.stack.ofSpace save.space.symm
  have keep : QKV.model (layerArgs v m) (Layers.saveLayer v m)=QKV.model v m := by
    unfold QKV.model Layers.saveLayer; rw [sp]
    exact stack.load_store_apart 56 44 ((word v 0).setWidth 32) (by decide) (by decide) (by decide) (by decide) (by decide)
  have weight := memLoad_memStore_apart_kernel m (n:=64) ((word v 0).setWidth 32) start.weights.1 start.weightsApart
  constructor
  · rw [keep,← model]; change word (layerArgs v m) 12=memLoad (Layers.saveLayer v m) (word v 7+48) 64
    apply Eq.trans _ weight.symm; simp [word,layerArgs] <;> rfl
  · simpa [word,layerArgs] using index
  · have reg : word (layerArgs v m) 10=word v 8 <<< 2 := by unfold word layerArgs; rw [Vector.getElem_set_self]; rfl
    rw [reg,index,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul,Nat.mul_assoc]

/-- The concrete quantizer return is reachable from the supplied entry.
    Its cache contract exposes the reachable post-rotation store and
    identifies the original cells of both installed rows. -/
def RowsFrom (start : Thread KernelData) (budget : Nat) (v w : Regs) (m n : KernelData) (layer pos : Nat) (file q s : BitVec 64) : Prop :=
  LayerWeights v m layer ∧ ∃ a k, StepsLe img budget start (atBlock 28 (b28 π) a k) ∧ QueryReady v a m k pos ∧
    KeptBytes m k (beforeWrites v m pos q s) ∧ KeptBytes k n (QKV.toHeadsWrites (queryArgs v m) m layer pos file q s) ∧ QKV.CacheContents a w k n layer pos

private theorem enterHeads {v a m k layer pos file q s} (layout : HeadLayout v m layer pos file q s)
    (r : QueryReady v a m k pos) (f : KeptBytes m k (beforeWrites v m pos q s)) (ctrl : Rope.Powf.DefaultControl v) :
    ∃ w n, StepsLe img 101581111 (atBlock 28 (b28 π) a k) (atBlock 46 (b46 π) w n) ∧
      QKV.HeadInputs (queryArgs v m) w m n layer pos ∧ QKV.CacheContents a w k n layer pos ∧
      KeptBytes k n (QKV.toHeadsWrites (queryArgs v m) m layer pos file q s) := by
  have sp : word (queryArgs v m) 4=word v 4 := by simp [word,queryArgs]
  have ptr : word (queryArgs v m) 5=memLoad m (word v 4+112) 64 := by simp [word,queryArgs] <;> rfl
  have dir : a[22]=(queryArgs v m)[22] := by simpa [queryArgs] using r.df
  obtain ⟨p,addr⟩ := QKV.resume layout.projection layout.apart f (r.sp.trans sp.symm) (r.ptr.trans ptr.symm) r.dim
    (sp.symm ▸ r.width) ((congrArg Prod.snd r.controls).trans ctrl)
  obtain ⟨cache,range,wr⟩ := QKV.resumeCache layout.projection layout.cache layout.apart f addr r.dim dir
  obtain ⟨w,n,steps,h,rows,store⟩ := QKV.install p cache
  exact ⟨w,n,steps,h.before layout.cache layout.apart f addr range (by simpa [word,queryArgs] using r.residual)
    dir (by simpa [savedControls,queryArgs] using r.controls),rows,wr ▸ store⟩

/-- From the first layer's reduction to head zero, including QKV quantization,
    all projection and rotary calls and both complete cache rows. -/
theorem toHeads {v m layer pos file q s} (p : Input v m) (u : QuantInput v m pos q s)
    (h : HeadLayout v m layer pos file q s) (weights : LayerWeights v m layer) (ctrl : Rope.Powf.DefaultControl v) :
    ∃ w n, StepsLe img 101829513 (atBlock 7 (b7 π) v m) (atBlock 46 (b46 π) w n) ∧
      QKV.HeadInputs (queryArgs v m) w m n layer pos ∧ RowsFrom (atBlock 7 (b7 π) v m) 248402 v w m n layer pos file q s ∧
      KeptBytes m n (toHeadWrites v m layer pos file q s) := by
  obtain ⟨a,k,reduce,r,f⟩ := reduce p u (Rope.maskedControl ctrl)
  obtain ⟨w,n,rest,heads,rows,g⟩ := enterHeads h r f ctrl
  exact ⟨w,n,reduce.trans rest,heads,⟨weights,a,k,reduce,r,f,g,rows⟩,f.trans g⟩

/-- A nonfinal dispatch enters the next layer through block 152's actual
    counter spill. Head zero refers to the new layer stored at that branch. -/
theorem nextHeads {v m layer pos file q s} (start : NextInput v m)
    (p : Input (layerArgs v m) (Layers.saveLayer v m))
    (u : QuantInput (layerArgs v m) (Layers.saveLayer v m) pos q s)
    (h : HeadLayout (layerArgs v m) (Layers.saveLayer v m) layer pos file q s)
    (model : word v 7=QKV.model v m) (index : word v 8=BitVec.ofNat 64 (layer*4096))
    (ctrl : Rope.Powf.DefaultControl v) :
    let a := layerArgs v m; let k := Layers.saveLayer v m
    ∃ w n, StepsLe img 101829521 (atBlock 152 (b152 π) v m) (atBlock 46 (b46 π) w n) ∧
      QKV.HeadInputs (queryArgs a k) w k n layer pos ∧ RowsFrom (atBlock 152 (b152 π) v m) 248410 a w k n layer pos file q s ∧
      KeptBytes k n (toHeadWrites a k layer pos file q s) ∧
      KeptBytes m n ([(word v 4+44,4)] ++ toHeadWrites a k layer pos file q s) := by
  have weights := branchWeights start u model index
  obtain ⟨a,k,reduce,r,f,_⟩ := nextLayer start p u (Rope.maskedControl ctrl)
  have sp : word (layerArgs v m) 4=word v 4 := by simp [word,layerArgs]
  have f' : KeptBytes (Layers.saveLayer v m) k (beforeWrites (layerArgs v m) (Layers.saveLayer v m) pos q s) := by simpa only [beforeWrites,sp] using f
  clear f
  have f := f'
  obtain ⟨w,n,rest,heads,rows,g⟩ := enterHeads h r f (by simpa [Rope.Powf.DefaultControl,layerArgs] using ctrl)
  have save : KeptBytes m (Layers.saveLayer v m) [(word v 4+44,4)] := KeptBytes.store ..
  exact ⟨w,n,reduce.trans rest,heads,⟨weights,a,k,reduce,r,f,g,rows⟩,f.trans g,save.trans (f.trans g)⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
