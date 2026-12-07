import ProvableZdr.Llama2c.Compute.Forward.Cache.Heads

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Projection (Outside)
private noncomputable abbrev img := Img.image

def byteIndex (layer pos : Nat) := BitVec.ofNat 64 (layer*67108864+pos*16384)
def keyAt (v : Regs) (m : KernelData) (layer pos : Nat) := byteIndex layer pos+memLoad m (model v m+248) 64
def valueAt (v : Regs) (m : KernelData) (layer pos : Nat) := memLoad m (model v m+256) 64+byteIndex layer pos
def sourceV (v : Regs) (m : KernelData) := memLoad m (model v m+224) 64
def firstWrites (sp row : BitVec 64) : List Range := [(sp+128,8),(sp-8,8),(row,16384)]
def lastWrites (sp row : BitVec 64) : List Range := [(sp-8,8),(row,16384)]

structure Buffers (v : Regs) (m : KernelData) (layer pos : Nat) : Prop where
  origin : Origin v m layer
  stack : Musl.Fmt.Region m (word v 4) 280
  posLt : pos<512
  position : memLoad m (word v 4+232) 64=BitVec.ofNat 64 (pos*4096)
  key : Readable m (word v 5) 16384
  value : Readable m (sourceV v m) 16384
  keyDst : Writable img.code m (keyAt v m layer pos) 16384
  valueDst : Writable img.code m (valueAt v m layer pos) 16384
  push : Writable img.code m (word v 4-8) 8
  retRead : Readable m (word v 4-8) 8
  keyMove : NumDisjoint (word v 5,16384) (keyAt v m layer pos,16384)
  valueMove : NumDisjoint (sourceV v m,16384) (valueAt v m layer pos,16384)
  keyRet : NumDisjoint (word v 4-8,8) (keyAt v m layer pos,16384)
  valueRet : NumDisjoint (word v 4-8,8) (valueAt v m layer pos,16384)
  keyScratch : Outside (word v 5,16384) [(word v 4+8,4),(word v 4+128,8),(word v 4-8,8)]
  valueScratch : Outside (sourceV v m,16384) ((word v 4+8,4)::firstWrites (word v 4) (keyAt v m layer pos))
  modelKey : Outside (model v m,264) (firstWrites (word v 4) (keyAt v m layer pos))
  keyAfter : Outside (keyAt v m layer pos,16384) (lastWrites (word v 4) (valueAt v m layer pos))
  layerAfter : Outside (word v 4+128,8) (lastWrites (word v 4) (keyAt v m layer pos) ++ lastWrites (word v 4) (valueAt v m layer pos))
  df : v[22].get 1=0

private theorem atByte (layer pos : Nat) :
    (index layer+BitVec.ofNat 64 (pos*4096)) <<< 2=byteIndex layer pos := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl]
  unfold index byteIndex
  rw [← BitVec.ofNat_add,← BitVec.ofNat_mul]; congr 1; omega

/-- Both call preconditions follow from the layout before the rotary exit.
    The destinations use the actual 64 MiB layer stride and 16 KiB token stride. -/
theorem Buffers.calls {v m layer pos a k} (p : Buffers v m layer pos) (r : Ready v a m layer)
    (f : KeptBytes m k [(word v 4+8,4)]) :
    PairSpace a k ∧ Site.key.dst a k=keyAt v m layer pos ∧ valueRow a k=valueAt v m layer pos ∧
      valueSrc a k=sourceV v m := by
  have modelApart : Apart m (model v m) 264 (word v 4+8) 4 := by
    have addr : (word v 4+8).toNat=(word v 4).toNat+8 := toNat_add_ofNat p.origin.stack.1 (by decide : 8<240)
    exact p.origin.apart.sub p.origin.stack.1 (by change (word v 4).toNat≤(word v 4+8).toNat; omega)
      (by change (word v 4+8).toNat+4≤(word v 4).toNat+240; omega)
  have field (i : Nat) (fit : Fits i 8 264) : memLoad k (model v m+BitVec.ofNat 64 i) 64=memLoad m (model v m+BitVec.ofNat 64 i) 64 := by
    apply f.load (fit.read p.origin.model).1
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    have addr := toNat_add_ofNat p.origin.model.1 (by have := fit.ending; omega : i<264)
    have end_ := fit.ending
    exact (modelApart.symm.sub p.origin.model.1 (by omega) (by omega)).symm
  have posSame : memLoad k (word a 4+232) 64=BitVec.ofNat 64 (pos*4096) := by
    rw [r.sp]; apply Eq.trans _ p.position
    apply f.load ((⟨by decide,by decide⟩ : Fits 232 8 240).read p.origin.stack).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact p.stack.apartAt 232 8 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have off : rowOffset a k=byteIndex layer pos := by unfold rowOffset; rw [r.index,posSame,atByte]
  have key : Site.key.dst a k=keyAt v m layer pos := by
    change rowOffset a k+memLoad k (word a 15+248) 64=_; rw [off,r.model,show memLoad k (model v m+248) 64=_ from field 248 ⟨by decide,by decide⟩]; rfl
  have val : valueRow a k=valueAt v m layer pos := by change word a 3+rowOffset a k=_; rw [r.values,off]; rfl
  have srcV : valueSrc a k=sourceV v m := by unfold valueSrc; rw [r.model]; exact field 224 ⟨by decide,by decide⟩
  have keyWrites : Site.key.writes a k=firstWrites (word v 4) (keyAt v m layer pos) := by
    change [(word a 4+128,8),(word a 4-8,8),(Site.key.dst a k,16384)]=_; rw [key,r.sp]; rfl
  have valWrites : valueWrites a k=lastWrites (word v 4) (valueAt v m layer pos) := by
    unfold valueWrites; rw [r.sp,val]; rfl
  have outside (i : Nat) (fit : Fits i 8 264) : Outside (model v m+BitVec.ofNat 64 i,8) (firstWrites (word v 4) (keyAt v m layer pos)) := by
    intro y hy
    obtain ⟨low,apart⟩ := p.modelKey y hy
    have room := fit.ending
    have addr := toNat_add_ofNat p.origin.model.1 (by omega : i<264)
    refine ⟨low,?_⟩; unfold NumDisjoint at apart ⊢; dsimp only at apart ⊢; omega
  have descApart : Apart k (word a 15+248) 8 (word a 4+128) 8 := by
    rw [r.model,r.sp]
    obtain ⟨user,apart⟩ := outside 248 ⟨by decide,by decide⟩ (word v 4+128,8) (by simp [firstWrites])
    exact Apart.of_space' f.space (p.origin.injective.apart ((⟨by decide,by decide⟩ : Fits 248 8 264).read p.origin.model).1 user apart)
  have df : a[22].get 1=0 := r.df.symm ▸ p.df
  have copyKey : CopyInput .key a k := ⟨(fun _ => r.sp.symm ▸ f.readable ((⟨by decide,by decide⟩ : Fits 232 8 240).read p.origin.stack)),
    (fun _ => r.sp.symm ▸ f.writable (p.stack.writeAt 128 8 (by decide) (by decide))),
    (fun _ => ⟨r.model.symm ▸ f.readable ((⟨by decide,by decide⟩ : Fits 248 8 264).read p.origin.model),descApart⟩),
    (fun h => by cases h),r.length,(show Readable k (word a 6) 16384 from r.key.symm ▸ f.readable p.key),key.symm ▸ f.writable p.keyDst,r.sp.symm ▸ f.writable p.push,
    r.sp.symm ▸ f.readable p.retRead,by change NumDisjoint (word a 6,16384) _; rw [r.key,key]; exact p.keyMove,
    by rw [key,r.sp]; exact p.keyRet,p.origin.injective.of_space f.space,df⟩
  refine ⟨⟨copyKey,?_,r.stride,?_,?_,srcV.symm ▸ f.readable p.value,val.symm ▸ f.writable p.valueDst,?_,?_,?_,?_,?_⟩,key,val,srcV⟩
  · intro x hx
    change x ∈ [(word a 4+128,8),(word a 4-8,8)] at hx
    rw [r.sp] at hx; rw [r.key]
    obtain ⟨user,apart⟩ := p.keyScratch x (List.mem_cons_of_mem _ hx)
    exact Apart.of_space' f.space (p.origin.injective.apart p.key.1 user apart)
  · rw [r.model]; exact f.readable ((⟨by decide,by decide⟩ : Fits 224 8 264).read p.origin.model)
  · rw [r.model,keyWrites]; exact outside 224 ⟨by decide,by decide⟩
  · rw [srcV,keyWrites]; exact fun x hx => p.valueScratch x (List.mem_cons_of_mem _ hx)
  · rw [srcV,val]; exact p.valueMove
  · rw [r.sp,val]; exact p.valueRet
  · rw [key,valWrites]; exact p.keyAfter
  · rw [r.sp,key,valWrites]; exact p.layerAfter

end ProvableZdr.Llama2c.Compute.Forward.Cache
