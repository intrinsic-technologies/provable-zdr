import ProvableZdr.Llama2c.Compute.Forward.Cache.Select

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Projection (Outside)
private noncomputable abbrev img := Img.image

/-- Stack fields needed when entering the cache phase after the QKV and rotary
    writes. The low word at RSP+8 and the residual save at RSP+64 have already
    been assigned by rotary and are handled by the code that consumes them. -/
def inputs : List (Nat × Nat) := [(44,32),(48,64),(56,64),(76,32),(136,32),(232,64),(240,64)]

structure Stable (v : Regs) (m : KernelData) (W : List Range) : Prop where
  stack : ∀ i bits, (i,bits) ∈ inputs → Outside (word v 4+BitVec.ofNat 64 i,bits/8) W
  model : Outside (Cache.model v m,264) W

structure Addresses (v a : Regs) (m n : KernelData) (layer pos : Nat) : Prop where
  model : Cache.model a n=Cache.model v m
  value : sourceV a n=sourceV v m
  key : keyAt a n layer pos=keyAt v m layer pos
  row : valueAt a n layer pos=valueAt v m layer pos
  before : beforeHeads a n layer pos=beforeHeads v m layer pos
  frame : installedWrites a n layer pos=installedWrites v m layer pos

/-- Transport all cache permissions, separation and memory values from before
    the projections. The new key source is the current rotated key buffer. -/
theorem preserve {v m a n layer pos W} (p : Buffers v m layer pos) (s : Settings v m layer pos)
    (i : SelectionInput v m layer pos) (f : KeptBytes m n W) (stable : Stable v m W)
    (sp : word a 4=word v 4) (key : word a 5=word v 5) (width : word a 3=128)
    (dim : word a 12=4096) (df : a[22]=v[22]) :
    Buffers a n layer pos ∧ Settings a n layer pos ∧ SelectionInput a n layer pos ∧ Addresses v a m n layer pos := by
  have inj := p.origin.injective
  have load (ix bits : Nat) (mem : (ix,bits) ∈ inputs) (fit : Fits ix (bits/8) 280) :
      memLoad n (word a 4+BitVec.ofNat 64 ix) bits=memLoad m (word v 4+BitVec.ofNat 64 ix) bits := by
    rw [sp]; exact f.load_disj inj (fit.read p.stack.read).1 (stable.stack ix bits mem)
  have model : Cache.model a n=Cache.model v m := load 56 64 (by decide) ⟨by decide,by decide⟩
  have field (ix bits : Nat) (fit : Fits ix (bits/8) 264) :
      memLoad n (Cache.model a n+BitVec.ofNat 64 ix) bits=memLoad m (Cache.model v m+BitVec.ofNat 64 ix) bits := by
    rw [model]; exact stable.model.field f inj p.origin.model fit
  have src : sourceV a n=sourceV v m := field 224 64 ⟨by decide,by decide⟩
  have dstK : keyAt a n layer pos=keyAt v m layer pos := congrArg (byteIndex layer pos+·) (field 248 64 ⟨by decide,by decide⟩)
  have dstV : valueAt a n layer pos=valueAt v m layer pos := congrArg (·+byteIndex layer pos) (field 256 64 ⟨by decide,by decide⟩)
  have rows : rowWrites a n layer pos=rowWrites v m layer pos := by unfold rowWrites; rw [sp,dstK,dstV]
  have before : beforeHeads a n layer pos=beforeHeads v m layer pos := by unfold beforeHeads; rw [sp,rows]
  have after : installedWrites a n layer pos=installedWrites v m layer pos := by unfold installedWrites; rw [sp,before]
  have origin : Origin a n layer := ⟨p.origin.layerLt,width,sp.symm ▸ f.readable p.origin.stack,sp.symm ▸ f.writable p.origin.spill,
    model.symm ▸ f.readable p.origin.model,by rw [sp,model]; exact Apart.of_space' f.space p.origin.apart,
    (load 44 32 (by decide) ⟨by decide,by decide⟩).trans p.origin.number,(load 136 32 (by decide) ⟨by decide,by decide⟩).trans p.origin.dim,
    (load 48 64 (by decide) ⟨by decide,by decide⟩).trans p.origin.stride,(field 24 32 ⟨by decide,by decide⟩).trans p.origin.seqLen,
    inj.of_space f.space⟩
  have buf : Buffers a n layer pos := by
    refine ⟨origin,sp.symm ▸ p.stack.ofSpace f.space,p.posLt,(load 232 64 (by decide) ⟨by decide,by decide⟩).trans p.position,
      key.symm ▸ f.readable p.key,src.symm ▸ f.readable p.value,dstK.symm ▸ f.writable p.keyDst,dstV.symm ▸ f.writable p.valueDst,
      sp.symm ▸ f.writable p.push,sp.symm ▸ f.readable p.retRead,?_,?_,?_,?_,?_,?_,?_,?_,?_,df.symm ▸ p.df⟩
    · rw [key,dstK]; exact p.keyMove
    · rw [src,dstV]; exact p.valueMove
    · rw [sp,dstK]; exact p.keyRet
    · rw [sp,dstV]; exact p.valueRet
    · rw [sp,key]; exact p.keyScratch
    · rw [sp,src,dstK]; exact p.valueScratch
    · rw [sp,model,dstK]; exact p.modelKey
    · rw [sp,dstK,dstV]; exact p.keyAfter
    · rw [sp,dstK,dstV]; exact p.layerAfter
  refine ⟨buf,⟨dim,(field 12 32 ⟨by decide,by decide⟩).trans s.heads,(load 240 64 (by decide) ⟨by decide,by decide⟩).trans s.bytes,
    ?_,?_,?_,?_,?_⟩,⟨(load 76 32 (by decide) ⟨by decide,by decide⟩).trans i.position,?_,?_,?_⟩,
    ⟨model,src,dstK,dstV,before,after⟩⟩
  · rw [model,before]; exact s.headsKept
  · rw [sp,before]; exact s.bytesKept
  · rw [sp,rows]; exact s.widthKept
  · rw [sp,dstK]; exact s.keyKept
  · rw [sp,dstV]; exact s.valueKept
  · rw [sp,after]; exact i.keepPosition
  · rw [sp,after]; exact i.keepModel
  · rw [model,after]; exact i.keepFields

end ProvableZdr.Llama2c.Compute.Forward.Cache
