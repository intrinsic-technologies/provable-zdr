import ProvableZdr.Llama2c.Compute.Forward.Cache.Call
import ProvableZdr.Llama2c.Img.Evals58

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 18000

def model (v : Regs) (m : KernelData) := memLoad m (word v 4+56) 64
def index (layer : Nat) := BitVec.ofNat 64 (layer*16777216)

structure Origin (v : Regs) (m : KernelData) (layer : Nat) : Prop where
  layerLt : layer<32
  width : word v 3=128
  stack : Readable m (word v 4) 240
  spill : Writable img.code m (word v 4+8) 4
  model : Readable m (Cache.model v m) 264
  apart : Apart m (Cache.model v m) 264 (word v 4) 240
  number : memLoad m (word v 4+44) 32=BitVec.ofNat 32 layer
  dim : memLoad m (word v 4+136) 32=4096
  stride : memLoad m (word v 4+48) 64=16384
  seqLen : memLoad m (Cache.model v m+24) 32=4096
  injective : AllInjective m

structure Ready (v a : Regs) (m : KernelData) (layer : Nat) : Prop where
  index : layerIndex a=Cache.index layer
  length : word a 2=16384
  values : word a 3=memLoad m (Cache.model v m+256) 64
  sp : word a 4=word v 4
  key : word a 6=word v 5
  width : word a 9=128
  dim : a[12]=v[12]
  stride : word a 13=16384
  residual : word a 14=memLoad m (word v 4+64) 64
  model : word a 15=Cache.model v m
  df : a[22]=v[22]
  controls : savedControls a=savedControls v

private theorem count (i : Fin 32) :
    cbwSpec 64 (((BitVec.ofNat 32 i.val*4096*4096).setWidth 64).setWidth 32)=index i.val := by
  have all : ∀ j : Fin 32, cbwSpec 64 (((BitVec.ofNat 32 j.val*4096*4096).setWidth 64).setWidth 32)=index j.val := by decide +kernel
  exact all i

/-- Leave the rotary loop, restore the residual pointer, and compute the
    signed layer index and 16,384-byte copy length for the two cache rows. -/
theorem beginCopies {v m l} (p : Origin v m l) :
    ∃ a k, StepsLe img 24 (atBlock 40 (b40 π) v m) (atBlock 42 (b42 π) a k) ∧ Ready v a m l ∧
      memLoad k (word v 4+8) 32=128 ∧ KeptBytes m k [(word v 4+8,4)] := by
  let sp := word v 4
  let k := memStore m (sp+8) (128 : BitVec 32)
  have f : KeptBytes m k [(sp+8,4)] := KeptBytes.store ..
  have low := p.stack.1
  have a8 : (sp+8).toNat=sp.toNat+8 := toNat_add_ofNat low (by decide : 8<240)
  have stack (off bits : Nat) (fit : Fits off (bits/8) 240) (later : 12≤off) :
      memLoad k (sp+BitVec.ofNat 64 off) bits=memLoad m (sp+BitVec.ofNat 64 off) bits := by
    apply f.load (fit.read p.stack).1
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    have addr : (sp+BitVec.ofNat 64 off).toNat=sp.toNat+off := toNat_add_ofNat low (by have := fit.ending; have := fit.positive; omega)
    exact p.injective.apart (fit.read p.stack).1 p.spill.1 (Or.inr (by change (sp+8).toNat+4≤(sp+BitVec.ofNat 64 off).toNat; omega))
  have modelField (off bits : Nat) (fit : Fits off (bits/8) 264) :
      memLoad k (Cache.model v m+BitVec.ofNat 64 off) bits=memLoad m (Cache.model v m+BitVec.ofNat 64 off) bits := by
    apply f.load (fit.read p.model).1
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    have addr := toNat_add_ofNat p.model.1 (by have := fit.ending; have := fit.positive; omega : off<264)
    have space := fit.ending
    have field := (p.apart.symm.sub p.model.1 (b:=Cache.model v m+BitVec.ofNat 64 off) (k:=bits/8) (by omega) (by omega)).symm
    exact field.sub low (by change sp.toNat≤(sp+8).toNat; omega) (by change (sp+8).toNat+4≤sp.toNat+240; omega)
  have r64 : Readable m (word v 4+64) 8 := (⟨by decide,by decide⟩ : Fits 64 8 240).read p.stack
  have load : ∃ u, (atBlock 40 (b40 π) v m).blockStep img=.next (atBlock 41 (b41 π) u m) ∧
      word u 9=128 ∧ word u 14=memLoad m (word v 4+64) 64 ∧ u[4]=v[4] ∧ u[5]=v[5] ∧ u[12]=v[12] ∧ u[22]=v[22] ∧
      savedControls u=savedControls v := by
    have width := p.width
    simp only [word] at r64 width
    unfold atBlock; rw [Thread.blockStep_enter lookup,b40_eval]
    simp only [r64,width,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,restore,u9,u14,us,ubp,u12,udf,ctrl⟩ := load
  have r56 : Readable m (sp+56) 8 := (⟨by decide,by decide⟩ : Fits 56 8 240).read p.stack
  have r44 : Readable m (sp+44) 4 := (⟨by decide,by decide⟩ : Fits 44 4 240).read p.stack
  have r136 : Readable k (sp+136) 4 := f.readable ((⟨by decide,by decide⟩ : Fits 136 4 240).read p.stack)
  have r48 : Readable k (sp+48) 8 := f.readable ((⟨by decide,by decide⟩ : Fits 48 8 240).read p.stack)
  have r24 : Readable k (Cache.model v m+24) 4 := f.readable ((⟨by decide,by decide⟩ : Fits 24 4 264).read p.model)
  have r256 : Readable k (Cache.model v m+256) 8 := f.readable ((⟨by decide,by decide⟩ : Fits 256 8 264).read p.model)
  have dim : memLoad k (sp+136) 32=4096 := (stack 136 32 ⟨by decide,by decide⟩ (by decide)).trans p.dim
  have stride : memLoad k (sp+48) 64=16384 := (stack 48 64 ⟨by decide,by decide⟩ (by decide)).trans p.stride
  have seq : memLoad k (Cache.model v m+24) 32=4096 := (modelField 24 32 ⟨by decide,by decide⟩).trans p.seqLen
  have value : memLoad k (Cache.model v m+256) 64=memLoad m (Cache.model v m+256) 64 := modelField 256 64 ⟨by decide,by decide⟩
  have move : ∃ a, (atBlock 41 (b41 π) u m).blockStep img=.next (atBlock 42 (b42 π) a k) ∧ Ready v a m l := by
    have wr := p.spill; have number := p.number
    simp only [k,sp,Cache.model,word] at r56 r44 wr r136 r48 r24 r256 number dim stride seq value u9
    unfold atBlock; rw [Thread.blockStep_enter lookup,b41_eval]
    simp only [us,u9,show (128 : BitVec 64).setWidth 32=(128 : BitVec 32) by rfl,r56,r44,wr,r136,r48,r24,r256,number,dim,stride,seq,value,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨count ⟨l,p.layerLt⟩,rfl,rfl,rfl,(show word u 5=word v 5 from congrArg (Value.get 64) ubp),u9,u12,rfl,u14,rfl,udf,ctrl⟩
  obtain ⟨a,step,post⟩ := move
  have one := StepsLe.blockAt lookup restore (by decide : max 1 (counts 40).length≤5)
  have two := StepsLe.blockAt lookup step (by decide : max 1 (counts 41).length≤19)
  exact ⟨a,k,one.trans two,post,memLoad_memStore_kernel img.code m _ (by decide) (by decide) _ p.spill,f⟩

end ProvableZdr.Llama2c.Compute.Forward.Cache
