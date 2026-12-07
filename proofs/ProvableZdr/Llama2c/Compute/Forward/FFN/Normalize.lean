import ProvableZdr.Llama2c.Compute.Forward.FFN.Reduce
import ProvableZdr.Llama2c.Compute.Forward.FFN.Pack
import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.ScalePhase

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
open Heads.Layer
private noncomputable abbrev img := Img.image

def offset (layer : Nat) := BitVec.ofNat 64 (layer*16384)
def normOutput (v : Regs) (m : KernelData) := memLoad m (Scores.model v m+144) 64
def normWeights (v : Regs) (m : KernelData) (layer : Nat) := memLoad m (Scores.model v m+56) 64+offset layer

def beforeScale (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) :=
  projectedWrites v m pos layer file q scale ++ RMSNorm.Root.writes (word v 4)

structure ScaleInput (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) : Prop where
  root : RootSpace m (word v 4)
  layerOffset : memLoad m (word v 4+200) 64=offset layer
  offsetApart : Projection.Outside (word v 4+200,8) (beforeScale v m pos layer file q scale)
  boundApart : Projection.Outside (word v 4+192,4) (beforeScale v m pos layer file q scale)
  weights : Readable m (normWeights v m layer) 16384
  out : Writable img.code m (normOutput v m) 16384
  weightApart : NumDisjoint (normWeights v m layer,16384) (normOutput v m,16384)
  residualApart : NumDisjoint (memLoad m (word v 4+264) 64,16384) (normOutput v m,16384)

private theorem RootSpace.after {m n sp spans} (s : RootSpace m sp) (f : KeptBytes m n spans) : RootSpace n sp :=
  ⟨⟨f.readable s.call.slot,f.writable s.call.save,f.readable s.call.retRead,f.writable s.call.push,
    Apart.of_space' f.space s.call.distinct⟩,f.readable s.eps,f.readable s.one,f.readable s.divisor⟩

private theorem Reduced.preserve {v a b m pos} (r : Reduced v a m pos) (k : RootRegs a b) : Reduced v b m pos :=
  ⟨k.sp.trans r.sp,k.regs.1.trans r.out,k.regs.2.1.trans r.weights,k.width,k.regs.2.2.1.trans r.dim,
    k.regs.2.2.2.1.trans r.scoresEnd,k.regs.2.2.2.2.1.trans r.x,k.regs.2.2.2.2.2.1.trans r.descriptor,
    k.regs.2.2.2.2.2.2.trans r.controls⟩

/-- Execute all attention heads, the projection, the residual and the complete
    FFN RMSnorm. The next call quantizes the normalized hidden-layer input. -/
theorem normalize {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos)
    (quant : Quantizer v m q scale pos) (pr : Projector v m pos layer file q scale)
    (safe : Fields v m pos layer file q scale) (s : ScaleInput v m pos layer file q scale) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+33882858) (atBlock 46 (b46 π) v m) (atBlock 130 (b130 π) w n) ∧
      Reduced v w m pos ∧ w[22]=v[22] ∧
      KeptBytes m n (beforeScale v m pos layer file q scale ++ [(normOutput v m,16384)]) := by
  obtain ⟨a,k,reduce,ra,f⟩ := reduce fill p outer quant pr safe
  have mx := Rope.maskedControl p.initial.setup.controls
  obtain ⟨b,t,root,rb,g⟩ := reciprocal (ra.sp.symm ▸ s.root.after f) (MxcsrMasked.of_saved ra.controls mx) ra.width
  rw [ra.sp] at g
  have frame : KeptBytes m t (beforeScale v m pos layer file q scale) := f.trans g
  have live := ra.preserve rb
  have read (off len : Nat) (fit : Fits off len 280) := fit.read outer.stack
  have off : memLoad t (word b 4+200) 64=offset layer := by
    rw [live.sp]; exact (frame.load_disj (a:=word v 4+200) (n:=64) pr.kernel.injective (read 200 8 ⟨by decide,by decide⟩).1 s.offsetApart).trans s.layerOffset
  have bound : memLoad t (word b 4+192) 32=4095 := by
    rw [live.sp]; exact (frame.load_disj (a:=word v 4+192) (n:=32) pr.kernel.injective (read 192 4 ⟨by decide,by decide⟩).1 s.boundApart).trans pr.count
  have weights : rowWeights b t=normWeights v m layer := by unfold rowWeights normWeights; rw [live.weights,off]
  have out : word b 3=normOutput v m := live.out
  obtain ⟨c,pack,rc,coff⟩ := pack (live.sp.symm ▸ frame.readable (read 200 8 ⟨by decide,by decide⟩))
    (live.sp.symm ▸ frame.readable (read 192 4 ⟨by decide,by decide⟩)) bound live.width
    (weights.symm ▸ frame.readable s.weights) (live.x.symm ▸ frame.readable pr.x) (out.symm ▸ frame.writable s.out)
    (by rw [weights,out]; exact s.weightApart) (by rw [live.x,out]; exact s.residualApart)
  have ready := live.preserve rc
  have row : RMSNorm.Scale.weightsAt .ffn c=normWeights v m layer := by
    change word c 5+word c 7=_; rw [ready.weights,coff,off]; rfl
  have dst : RMSNorm.Scale.dst .ffn c=normOutput v m := ready.out
  obtain ⟨w,n,scaleStep,r,h⟩ := RMSNorm.Scale.phase lookup .ffn (v:=c) (m:=t) ready.dim (fun h => by cases h)
    (ready.x.symm ▸ frame.readable pr.x) (row.symm ▸ frame.readable s.weights) (dst.symm ▸ frame.writable s.out)
    (MxcsrMasked.of_saved ready.controls mx) (fun h => False.elim (h rfl))
  rw [dst] at h
  have total := (((reduce.trans root).trans pack).trans scaleStep).mono (by omega :
    32*costPerHead cost pos+33874596+24+24+8214≤32*costPerHead cost pos+33882858)
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := r.kept
  have endRegs : RootRegs c w := ⟨congrArg (Value.get 64) sp,⟨congrArg (Value.get 64) bx,congrArg (Value.get 64) bp,
    congrArg (Value.get 64) r12,congrArg (Value.get 64) r13,congrArg (Value.get 64) r14,congrArg (Value.get 64) r15,ctrl⟩,
    (congrArg (Value.get 64) r.r9).trans ready.width⟩
  exact ⟨w,n,total,ready.preserve endRegs,Basic.Direction.steps Basic.Direction.frozen lookup (b:=46) (body:=b46 π) rfl total,frame.trans h⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
