import ProvableZdr.Llama2c.Compute.Forward.Cache.Start
import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def valueRow (v : Regs) (m : KernelData) := Site.key.bx v m
def valueSrc (v : Regs) (m : KernelData) := memLoad m (word v 15+224) 64
def valueWrites (v : Regs) (m : KernelData) : List Range := [(word v 4-8,8),(valueRow v m,16384)]
def copyWrites (v : Regs) (m : KernelData) := Site.key.writes v m ++ valueWrites v m

structure PairSpace (v : Regs) (m : KernelData) : Prop where
  key : CopyInput .key v m
  keySource : ∀ x ∈ Site.key.spills v ++ [(word v 4-8,8)], Apart m (word v 6) 16384 x.1 x.2
  stride : word v 13=16384
  valueField : Readable m (word v 15+224) 8
  fieldApart : Outside (word v 15+224,8) (Site.key.writes v m)
  value : Readable m (valueSrc v m) 16384
  dst : Writable img.code m (valueRow v m) 16384
  valueApart : Outside (valueSrc v m,16384) (Site.key.writes v m)
  separate : NumDisjoint (valueSrc v m,16384) (valueRow v m,16384)
  retApart : NumDisjoint (word v 4-8,8) (valueRow v m,16384)
  keyApart : Outside (Site.key.dst v m,16384) (valueWrites v m)
  layerApart : Outside (word v 4+128,8) ([(word v 4-8,8),(Site.key.dst v m,16384)] ++ valueWrites v m)

/-- A byte in a row disjoint from the write frame keeps its entry value. -/
theorem rowByte {m n writes ptr len} (f : KeptBytes m n writes) (map : AllInjective m)
    (low : ptr.toNat+len≤Memory.userLimit) (apart : Outside (ptr,len) writes) (i : Nat) (hi : i<len) :
    memByte n (ptr+BitVec.ofNat 64 i)=memByte m (ptr+BitVec.ofNat 64 i) := by
  have at_ := toNat_add_ofNat low hi
  apply f.bytes _ (by omega)
  intro r hr
  obtain ⟨bound,disjoint⟩ := apart r hr
  exact ((map.apart low bound disjoint).symm.sub low (by omega) (by omega)).symm

structure Rows (v w : Regs) (m n : KernelData) : Prop where
  key : ∀ i<16384, memByte n (Site.key.dst v m+BitVec.ofNat 64 i)=memByte m (word v 6+BitVec.ofNat 64 i)
  value : ∀ i<16384, memByte n (valueRow v m+BitVec.ofNat 64 i)=memByte m (valueSrc v m+BitVec.ofNat 64 i)
  index : memLoad n (word v 4+128) 64=layerIndex v
  dst : word w 3=valueRow v m
  sp : word w 4=word v 4
  bp : word w 5=word v 5
  r12 : word w 12=word v 12
  r13 : word w 13=16384
  r14 : word w 14=word v 14
  r15 : word w 15=word v 15
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Copy both complete KV rows using the frozen memcpy. The final memory
    contains both original source rows and the layer index for the head loop. -/
theorem pair {v m} (p : PairSpace v m) :
    ∃ w n, StepsLe img 131144 (atBlock 42 (b42 π) v m) (atBlock 44 (b44 π) w n) ∧
      Rows v w m n ∧ KeptBytes m n (copyWrites v m) := by
  obtain ⟨a,k,key,ka,f,keyBytes,afterSpill⟩ := copy .key p.key p.keySource
  have value : Site.value.src a k=valueSrc v m := by
    change memLoad k (word a 15+224) 64=_; rw [ka.r15]
    exact f.load_disj (a:=word v 15+224) (n:=64) p.key.injective p.valueField.1 p.fieldApart
  have dst : Site.value.dst a k=valueRow v m := ka.bx
  have field : Readable k (word a 15+224) 8 := by rw [ka.r15]; exact f.readable p.valueField
  have space : CopyInput .value a k := ⟨(fun h => by cases h),(fun h => by cases h),(fun h => by cases h),
    (fun _ => field),ka.r13.trans p.stride,value.symm ▸ f.readable p.value,dst.symm ▸ f.writable p.dst,
    ka.sp.symm ▸ f.writable p.key.push,ka.sp.symm ▸ f.readable p.key.retRead,by rw [value,dst]; exact p.separate,
    by rw [ka.sp,dst]; exact p.retApart,p.key.injective.of_space f.space,ka.df.symm ▸ p.key.df⟩
  have returnWord : (word v 4-8,8) ∈ Site.key.writes v m := by simp [Site.writes,Site.spills]
  obtain ⟨retUser,avoid⟩ := p.valueApart _ returnWord
  have disjoint : Apart k (Site.value.src a k) 16384 (word a 4-8) 8 := by
    rw [value,ka.sp]; exact Apart.of_space' f.space (p.key.injective.apart p.value.1 retUser avoid)
  obtain ⟨w,n,copyValue,kw,g,valueBytes,_⟩ := copy .value space (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact disjoint)
  have writes : Site.value.writes a k=valueWrites v m := by
    change [(word a 4-8,8),(Site.value.dst a k,16384)]=_; rw [ka.sp,dst]; rfl
  rw [writes] at g
  rw [value,dst] at valueBytes
  have saved := memLoad_memStore_kernel img.code m (word v 4+128) (by decide) (by decide)
    (layerIndex v) (p.key.layer rfl)
  have same := afterSpill.trans g
  have idx : memLoad n (word v 4+128) 64=layerIndex v := by
    apply Eq.trans _ saved
    exact same.load_disj (a:=word v 4+128) (n:=64) (p.key.injective.of_space (Site.key.saved v m).space) (p.key.layer rfl).1 p.layerApart
  exact ⟨w,n,key.trans copyValue,⟨(fun i hi => (rowByte g (p.key.injective.of_space f.space) p.key.dst.1 p.keyApart i hi).trans
    (keyBytes i hi)),(fun i hi => (valueBytes i hi).trans (rowByte f p.key.injective p.value.1 p.valueApart i hi)),idx,
    kw.bx.trans ka.bx,kw.sp.trans ka.sp,kw.bp.trans ka.bp,kw.r12.trans ka.r12,kw.r13.trans (ka.r13.trans p.stride),
    kw.r14.trans ka.r14,kw.r15.trans ka.r15,kw.df.trans ka.df,kw.controls.trans ka.controls⟩,f.trans g⟩

end ProvableZdr.Llama2c.Compute.Forward.Cache
