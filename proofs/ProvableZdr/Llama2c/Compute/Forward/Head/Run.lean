import ProvableZdr.Llama2c.Compute.Forward.Head.Memory
import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.Musl.Libm.Frozen

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open WeightedSum (BeforeClear)

private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
private noncomputable abbrev πe := Img.place_expf

private theorem lookup : img.func "forward"=some (ir π) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.forward.fn,π⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

/-- From the first maximum load of a completed score row to the enclosing
    head counter. All accesses and callee preconditions refer to block 64. -/
theorem run {cost : Nat}
    (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v : Regs} {m score pos} (p : BeforeClear img.code π v m pos)
    (division : Softmax.Division.Input img.code π m (word v 4) score pos)
    (desc : Descriptor m (word v 4) score pos) (exp : Softmax.Exp.Space img.code π πe m (word v 4))
    (bottom : 12≤(word v 4).toNat) (last : memLoad m (word v 4+152) 64=BitVec.ofNat 64 (4*pos))
    (stop : word v 13=Softmax.Exp.scoreAt score (pos+1)) (spill : Writable img.code m (word v 4+80) 4) :
    ∃ w n, StepsLe img (207+cost+10*pos+690*(pos+1)+17*((pos+1)/4)) (atBlock 64 (b64 π) v m) (atBlock 97 (b97 π) w n) ∧
      word w 0=WeightedSum.cursor (WeightedSum.source v m) 16384 (pos+1) ∧ word w 1=WeightedSum.Clear.output m (word v 4) ∧
      word w 3=128 ∧ word w 4=word v 4 ∧ word w 5=word v 13 ∧ word w 12=WeightedSum.cursor (word v 12) 4096 (pos+1) ∧
      word w 13=word v 13 ∧ word w 14=word v 14 ∧ word w 15=WeightedSum.Clear.transformer m (word v 4) ∧
      word w 8=WeightedSum.Clear.headBase m (word v 4) ∧ word w 9=512 ∧ word w 11=WeightedSum.valuesBase v m ∧
      w[22]=v[22] ∧ savedControls w=savedControls v ∧ KeptBytes m n
        (Softmax.Scan.writes (word v 4) score pos ++ WeightedSum.Clear.writes (word v 4) (WeightedSum.Clear.output m (word v 4))) := by
  have maxStore : Writable img.code m (word v 4+24) 4 := by
    simpa using (⟨by decide,by decide⟩ : Fits 0 4 8).write p.space.scratch24
  obtain ⟨a,k,soft,bx,sp,sz,bp,r12,r13,r14,ctrl,f⟩ := Softmax.head lookup Musl.Libm.Frozen.lookups.exp division p.mx exp p.space.injective bottom
    last stop spill maxStore
  have df : a[22]=v[22] := Basic.Direction.steps Basic.Direction.frozen lookup (b:=64) (body:=b64 π) rfl soft
  have width : word a 3=128 := by rw [bx,p.width]; rfl
  have ptr := pointers p division desc bottom f
  have ready := beforeClear p division bottom f ptr sp width sz bp r12 r13 df ctrl
  obtain ⟨w,n,rows,ax,out,h,stack,scoreEnd,cacheEnd,stop',head,model,base,bytes,values,df',ctrl',wn⟩ :=
    WeightedSum.phase lookup fill ready
  have val : WeightedSum.valuesBase a k=WeightedSum.valuesBase v m := by unfold WeightedSum.valuesBase; rw [sp,ptr.cache]
  have src : WeightedSum.source a k=WeightedSum.source v m := by unfold WeightedSum.source; rw [val,r12]
  rw [sp,ptr.output] at wn out
  rw [sp,ptr.model] at model
  rw [sp,ptr.base] at base
  exact ⟨w,n,(soft.trans rows).mono (by omega),by rw [ax,src],out,h,stack.trans sp,scoreEnd.trans r13,
    by rw [cacheEnd,r12],stop'.trans r13,head.trans r14,model,base,bytes,values.trans val,
    df'.trans df,ctrl'.trans ctrl,f.trans wn⟩

end ProvableZdr.Llama2c.Compute.Forward.Head
