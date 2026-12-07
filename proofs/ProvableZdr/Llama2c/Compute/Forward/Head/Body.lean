import ProvableZdr.Llama2c.Compute.Forward.Head.Arguments

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock headRow)
open WeightedSum (cursor)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def writes (v : Regs) (m : KernelData) (h pos : Nat) :=
  Scores.Slots.writes (word v 4) ++ (Softmax.Scan.writes (word v 4) (headRow v m h) pos ++
    WeightedSum.Clear.writes (word v 4) (headOutput v m))

structure Result (v w : Regs) (m : KernelData) (h pos : Nat) : Prop where
  valuesEnd : word w 0=cursor (headValues v m h) 16384 (pos+1)
  output : word w 1=headOutput v m
  width : word w 3=128
  sp : word w 4=word v 4
  scoresEnd : word w 5=cursor (headRow v m h) 4 (pos+1)
  indexEnd : word w 12=cursor (Scores.rowIndex v m h) 4096 (pos+1)
  stop : word w 13=cursor (headRow v m h) 4 (pos+1)
  headCursor : word w 14=word v 14
  model : word w 15=Scores.model v m
  headBase : word w 8=memLoad m (Scores.model v m+144) 64
  bytes : word w 9=512
  values : word w 11=memLoad m (Scores.model v m+256) 64
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Execute one whole release attention head from its first transformer load
    to the head counter, for any of the 32 heads and 512 positions. -/
theorem body {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m h pos} (p : Entry img.code π Img.place_expf v m h pos) :
    ∃ w n, StepsLe img (271+cost+10*pos+1226*(pos+1)+17*((pos+1)/4))
      (atBlock 46 (b46 π) v m) (atBlock 97 (b97 π) w n) ∧ Result v w m h pos ∧ KeptBytes m n (writes v m h pos) := by
  have lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
    (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  obtain ⟨a,k,setup,r,slots,f⟩ := Scores.prepare lookup p.setup
  have ptr := p.pointers r slots f
  have desc : Descriptor k (word a 4) (word a 10) pos := by
    constructor
    · rw [ptr.model,r.sp,r.score]; exact fun x hx => Apart.of_space' f.space (p.soft.output x hx)
    · rw [ptr.model,r.sp,r.score]; exact fun x hx => Apart.of_space' f.space (p.soft.values x hx)
  have last : memLoad k (word a 4+152) 64=BitVec.ofNat 64 (4*pos) := by
    rw [r.sp]; exact (Scores.Slots.unchanged p.setup.addr.stack f
      (⟨by decide,by decide⟩ : Fits 152 (64/8) 168) (by decide)).trans p.last
  have spill : Writable img.code k (word a 4+80) 4 := by
    rw [r.sp]; exact f.writable ((⟨by decide,by decide⟩ : Fits 80 4 168).write p.setup.addr.stack.write)
  obtain ⟨w,n,rows,ax,out,width,sp,stop,idx,stop',head,model,base,bytes,cache,df,ctrl,frame⟩ :=
    scored fill (Scores.input p.setup p.buffers r f) (p.valueInputs r f ptr) (p.division r slots f)
      desc (r.sp.symm ▸ p.exp.kept f) (r.sp.symm ▸ p.bottom) last spill
  rw [ptr.output,r.sp,r.score] at frame
  exact ⟨w,n,(setup.trans rows).mono (by omega),⟨by rw [ax,ptr.source],out.trans ptr.output,width,sp.trans r.sp,
    stop.trans r.stop,by rw [idx,r.index],stop'.trans r.stop,head.trans (congrArg (Value.get 64) r.headCursor),
    model.trans ptr.model,base.trans ptr.base,bytes,cache.trans ptr.cache,df.trans r.df,ctrl.trans r.controls⟩,f.trans frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Head
