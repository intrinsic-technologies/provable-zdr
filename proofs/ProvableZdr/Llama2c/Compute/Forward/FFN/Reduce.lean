import ProvableZdr.Llama2c.Compute.Forward.Heads.Project
import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Reduction
import ProvableZdr.Llama2c.Img.Evals85

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Heads.Layer
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def projectedWrites (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) :=
  beforeMatmul v m pos q scale ++ ((matrix v m layer file q scale).writes ++ [(memLoad m (word v 4+264) 64,16384)])

structure Fields (v : Regs) (m : KernelData) (pos layer : Nat) (file q scale : BitVec 64) : Prop where
  model : Projection.Outside (word v 4+56,8) (projectedWrites v m pos layer file q scale)
  descriptor : Projection.Outside (Scores.model v m,264) (projectedWrites v m pos layer file q scale)

structure Reduced (v w : Regs) (m : KernelData) (pos : Nat) : Prop where
  sp : word w 4=word v 4
  out : word w 3=memLoad m (Scores.model v m+144) 64
  weights : word w 5=memLoad m (Scores.model v m+56) 64
  width : word w 9=128
  dim : word w 12=4096
  scoresEnd : word w 13=WeightedSum.cursor (Scores.headRow v m 31) 4 (pos+1)
  x : word w 14=memLoad m (word v 4+264) 64
  descriptor : word w 15=memLoad m (word v 4+112) 64
  controls : savedControls w=savedControls v

/-- Continue the attention projection directly into the FFN sum of squares.
    The model and the normalization weights are reloaded after the residual stores. -/
theorem reduce {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m pos layer file q scale} (p : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos)
    (quant : Quantizer v m q scale pos) (pr : Projector v m pos layer file q scale) (safe : Fields v m pos layer file q scale) :
    ∃ w n, StepsLe img (32*costPerHead cost pos+33874596) (atBlock 46 (b46 π) v m) (atBlock 173 (b173 π) w n) ∧
      Reduced v w m pos ∧ KeptBytes m n (projectedWrites v m pos layer file q scale) := by
  obtain ⟨a,n,attention,sp,bx,x,width,dim,stop,desc,df,ctrl,f⟩ := project fill p outer quant pr
  have lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
    (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  have first : Readable m (word v 4+56) 8 := (⟨by decide,by decide⟩ : Fits 56 8 168).read p.initial.setup.addr.stack.read
  have model : memLoad n (word a 4+56) 64=Scores.model v m := by
    rw [sp]; exact f.load_disj (n:=64) (a:=word v 4+56) pr.kernel.injective first.1 safe.model
  have rd : Readable n (word a 4+56) 8 := sp.symm ▸ f.readable first
  have r56 : Readable n (Scores.model v m+56) 8 := f.readable ((⟨by decide,by decide⟩ : Fits 56 8 264).read p.initial.model)
  have r144 : Readable n (Scores.model v m+144) 8 := f.readable ((⟨by decide,by decide⟩ : Fits 144 8 264).read p.initial.model)
  have field (off : Nat) (fit : Fits off 8 264) := safe.descriptor.field f pr.kernel.injective p.initial.model (bits:=64) fit
  have w56 : memLoad n (Scores.model v m+56) 64=memLoad m (Scores.model v m+56) 64 := field 56 ⟨by decide,by decide⟩
  have w144 : memLoad n (Scores.model v m+144) 64=memLoad m (Scores.model v m+144) 64 := field 144 ⟨by decide,by decide⟩
  have prep : ∃ b, (atBlock 179 (b179 π) a n).blockStep img=.next (atBlock 113 (b113 π) b n) ∧ Reduced v b m pos := by
    simp only [word] at rd model
    unfold atBlock; rw [Thread.blockStep_enter lookup,b179_eval]
    simp only [rd,model,r56,r144,w56,w144,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨sp,rfl,rfl,width,dim,stop,x,desc,ctrl⟩
  obtain ⟨b,move,bs⟩ := prep
  obtain ⟨w,scan,r⟩ := RMSNorm.reduce lookup .ffn (v:=b) (m:=n) bs.dim (fun h => by contradiction)
    (MxcsrMasked.of_saved bs.controls (Rope.maskedControl p.initial.setup.controls)) (bs.x.symm ▸ f.readable pr.x)
  obtain ⟨wb,ws,wp,wd,wt,wx,wdesc,wc⟩ := r.kept
  have set := StepsLe.blockAt lookup move (by decide : max 1 (counts 179).length≤8)
  exact ⟨w,n,((attention.trans set).trans scan).mono (by omega),⟨(congrArg (Value.get 64) ws).trans bs.sp,
    (congrArg (Value.get 64) wb).trans bs.out,(congrArg (Value.get 64) wp).trans bs.weights,
    (congrArg (Value.get 64) r.r9).trans bs.width,(congrArg (Value.get 64) wd).trans bs.dim,
    (congrArg (Value.get 64) wt).trans bs.scoresEnd,(congrArg (Value.get 64) wx).trans bs.x,
    (congrArg (Value.get 64) wdesc).trans bs.descriptor,wc.trans bs.controls⟩,f⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN
