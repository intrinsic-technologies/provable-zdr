import ProvableZdr.Llama2c.Compute.Forward.Scores.Time
import ProvableZdr.Llama2c.Compute.Forward.Head.Run

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open WeightedSum (BeforeClear)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

private theorem enlarge {m n W W'} (f : KeptBytes m n W) (incl : ∀ r ∈ W, r ∈ W') : KeptBytes m n W' :=
  ⟨f.eq,fun a bound apart => f.bytes a bound (fun r hr => apart r (incl r hr)),f.nextPage,
    fun page off bound away => f.cells page off bound (fun r hr => away r (incl r hr))⟩

/-- Score all keys up to the current position, normalize the entire score prefix,
    clear the output and accumulate all value vectors. Every premise describes
    the caller at entry to the first score row, or the linked memset contract. -/
theorem scored {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v : Regs} {m pos} (scores : Scores.Inputs img.code v m pos) (values : BeforeClear img.code π v m pos)
    (division : Softmax.Division.Input img.code π m (word v 4) (word v 10) pos)
    (desc : Descriptor m (word v 4) (word v 10) pos) (exp : Softmax.Exp.Space img.code π Img.place_expf m (word v 4))
    (bottom : 12≤(word v 4).toNat) (last : memLoad m (word v 4+152) 64=BitVec.ofNat 64 (4*pos))
    (spill : Writable img.code m (word v 4+80) 4) :
    ∃ w n, StepsLe img (207+cost+10*pos+1226*(pos+1)+17*((pos+1)/4)) (atBlock 51 (b51 π) v m) (atBlock 97 (b97 π) w n) ∧
      word w 0=WeightedSum.cursor (WeightedSum.source v m) 16384 (pos+1) ∧ word w 1=WeightedSum.Clear.output m (word v 4) ∧
      word w 3=128 ∧ word w 4=word v 4 ∧ word w 5=word v 13 ∧ word w 12=WeightedSum.cursor (word v 12) 4096 (pos+1) ∧
      word w 13=word v 13 ∧ word w 14=word v 14 ∧ word w 15=WeightedSum.Clear.transformer m (word v 4) ∧
      word w 8=WeightedSum.Clear.headBase m (word v 4) ∧ word w 9=512 ∧ word w 11=WeightedSum.valuesBase v m ∧
      w[22]=v[22] ∧ savedControls w=savedControls v ∧ KeptBytes m n
        (Softmax.Scan.writes (word v 4) (word v 10) pos ++ WeightedSum.Clear.writes (word v 4) (WeightedSum.Clear.output m (word v 4))) := by
  have lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
    (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  obtain ⟨a,k,dots,r,_,_,f⟩ := Scores.timeRows lookup scores
  obtain ⟨bx,sp,bp,r12,r13,r14,_,controls⟩ := r.saved
  have addr : word a 4=word v 4 := congrArg (Value.get 64) sp
  have stop : word a 13=word v 13 := congrArg (Value.get 64) r13
  have mem : (word v 10,4*(pos+1)) ∈ Softmax.Scan.writes (word v 4) (word v 10) pos := by
    simp [Softmax.Scan.writes,Softmax.Scan.expWrites,Softmax.Exp.stackWrites]
  have wide := enlarge f (fun x hx => List.mem_singleton.mp hx ▸ mem)
  have ptr := pointers values division desc bottom wide
  have next := beforeClear values division bottom wide ptr addr ((congrArg (Value.get 64) bx).trans values.width)
    (congrArg (Value.get 64) r.r9) (congrArg (Value.get 64) bp) (congrArg (Value.get 64) r12) stop r.df controls
  have desc' : Descriptor k (word v 4) (word v 10) pos := by
    constructor
    · rw [ptr.model]; exact fun range hr => Apart.of_space' f.space (desc.output range hr)
    · rw [ptr.model]; exact fun range hr => Apart.of_space' f.space (desc.values range hr)
  have last' := (Softmax.Scan.field division values.space.injective bottom wide
    (⟨by decide,by decide⟩ : Fits 152 (64/8) 168) (by decide) (by decide)).trans last
  obtain ⟨w,n,body,ax,out,width,stack,bp',kEnd,stop',head,model,base,sz,cache,df,ctrl,stores⟩ :=
    run fill next (addr.symm ▸ division.after f) (addr.symm ▸ desc') (addr.symm ▸ exp.kept f)
      (addr.symm ▸ bottom) (addr.symm ▸ last') (stop.trans scores.stop) (addr.symm ▸ f.writable spill)
  have cacheEq : WeightedSum.valuesBase a k=WeightedSum.valuesBase v m := by unfold WeightedSum.valuesBase; rw [addr,ptr.cache]
  have sourceEq : WeightedSum.source a k=WeightedSum.source v m := by
    unfold WeightedSum.source; rw [cacheEq,show word a 12=word v 12 from congrArg (Value.get 64) r12]
  rw [addr,ptr.output] at stores out
  rw [addr,ptr.model] at model
  rw [addr,ptr.base] at base
  refine ⟨w,n,(dots.trans body).mono (by omega),by rw [ax,sourceEq],out,width,stack.trans addr,bp'.trans stop,?_,
    stop'.trans stop,head.trans (congrArg (Value.get 64) r14),model,base,sz,cache.trans cacheEq,df.trans r.df,ctrl.trans controls,?_⟩
  · rw [kEnd,show word a 12=word v 12 from congrArg (Value.get 64) r12]
  · apply enlarge (f.trans stores)
    intro range hr
    rcases List.mem_append.mp hr with initial|later
    · obtain rfl := List.mem_singleton.mp initial; exact List.mem_append_left _ mem
    · exact later

end ProvableZdr.Llama2c.Compute.Forward.Head
