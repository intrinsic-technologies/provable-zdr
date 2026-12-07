import ProvableZdr.Llama2c.Compute.Forward.Head.Frame
import ProvableZdr.Llama2c.Compute.Forward.Heads

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

structure Counter (v : Regs) (m : KernelData) (h pos : Nat) : Prop where
  heads : memLoad m (Scores.model v m+12) 32=32
  stride : memLoad m (word v 4+120) 64=128
  headsApart : ∀ x ∈ writes v m h pos, Apart m (Scores.model v m+12) 4 x.1 x.2

structure Advanced (v w : Regs) (m : KernelData) (h pos : Nat) : Prop where
  count : word w 0=BitVec.ofNat 64 (h+1)
  sp : word w 4=word v 4
  width : word w 3=128
  bytes : word w 9=512
  cursor : word w 14=word v 14+128
  model : word w 7=Scores.model v m
  savedModel : word w 15=Scores.model v m
  scoresEnd : word w 13=WeightedSum.cursor (Scores.headRow v m h) 4 (pos+1)
  output : word w 1=headOutput v m
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Complete one head and branch on its updated counter. The first 31
    heads re-enter block 46. Head 31 reaches the projection setup at block 98. -/
theorem counted {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {v m h pos} (p : Entry img.code π Img.place_expf v m h pos) (c : Counter v m h pos) :
    ∃ w n, StepsLe img (296+cost+10*pos+1226*(pos+1)+17*((pos+1)/4)) (atBlock 46 (b46 π) v m)
      (if h<31 then atBlock 46 (b46 π) w n else atBlock 98 (b98 π) w n) ∧ Advanced v w m h pos ∧
      memLoad n (word v 4+72) 32=BitVec.ofNat 32 (h+1) ∧
      KeptBytes m n (writes v m h pos ++ [(word v 4+72,4)]) := by
  have lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
    (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  obtain ⟨a,k,run,r,f⟩ := body fill p
  have field' (off bits : Nat) (fit : Fits off (bits/8) 168) (away : localSafe off (bits/8)=true) :=
    field p f fit away
  let st := p.setup.addr.stack
  have low := st.read.1
  have model : Heads.model a k=Scores.model v m := by
    unfold Heads.model; rw [r.sp]; exact field' 56 64 ⟨by decide,by decide⟩ (by decide)
  have at56 : (word v 4+56).toNat=(word v 4).toNat+56 := toNat_add_ofNat low (by decide : 56<168)
  have at72 : (word v 4+72).toNat=(word v 4).toNat+72 := toNat_add_ofNat low (by decide : 72<168)
  have sr : Readable m (word v 4+56) 8 := (⟨by decide,by decide⟩ : Fits 56 8 168).read st.read
  have wr : Writable img.code m (word v 4+72) 4 := (⟨by decide,by decide⟩ : Fits 72 4 168).write st.write
  have countRd : Readable m (Scores.model v m+12) 4 := (⟨by decide,by decide⟩ : Fits 12 4 264).read p.model
  have leave : Apart m (Scores.model v m+12) 4 (word v 4) 168 := by
    have addr := toNat_add_ofNat p.model.1 (by decide : 12<264)
    change (Scores.model v m+12).toNat=(Scores.model v m).toNat+12 at addr
    exact (p.modelStack.symm.sub p.model.1 (by omega) (by omega)).symm
  have ready : Heads.Input img.code a k h := by
    refine ⟨p.setup.addr.headLt,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [r.sp]; simpa using f.readable ((⟨by decide,by decide⟩ : Fits 0 128 168).read st.read)
    · rw [r.sp]; exact (field' 72 32 ⟨by decide,by decide⟩ (by decide)).trans p.setup.addr.number
    · rw [r.sp]; exact f.writable wr
    · rw [r.sp]; exact Apart.of_space' f.space (st.injective.apart sr.1 wr.1 (Or.inl (by dsimp; omega)))
    · rw [model]; exact f.readable countRd
    · rw [model]; exact (f.load countRd.1 c.headsApart).trans c.heads
    · rw [model,r.sp]; exact Apart.of_space' f.space (leave.sub low (by omega) (by omega))
  obtain ⟨w,n,advance,s,next,stores⟩ := Heads.advance lookup ready
  rw [r.sp] at next stores
  have inc : memLoad k (word a 4+120) 64=128 := by
    rw [r.sp]; exact (field' 120 64 ⟨by decide,by decide⟩ (by decide)).trans c.stride
  exact ⟨w,n,(run.trans advance).mono (by omega),⟨s.count,(congrArg (Value.get 64) s.sp).trans r.sp,
    (congrArg (Value.get 64) s.bx).trans r.width,(congrArg (Value.get 64) s.r9).trans r.bytes,by rw [s.cursor,r.headCursor,inc],
    s.model.trans model,(congrArg (Value.get 64) s.r15).trans r.model,(congrArg (Value.get 64) s.r13).trans r.stop,
    (congrArg (Value.get 64) s.r1).trans r.output,s.df.trans r.df,s.controls.trans r.controls⟩,next,f.trans stores⟩

end ProvableZdr.Llama2c.Compute.Forward.Head
