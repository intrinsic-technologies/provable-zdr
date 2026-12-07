import ProvableZdr.Llama2c.Compute.Forward.Cache.Layout

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxHeartbeats 800000
open Scores (atBlock)
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def rowWrites (v : Regs) (m : KernelData) (layer pos : Nat) :=
  firstWrites (word v 4) (keyAt v m layer pos) ++ lastWrites (word v 4) (valueAt v m layer pos)
def beforeHeads (v : Regs) (m : KernelData) (layer pos : Nat) := [(word v 4+8,4)] ++ rowWrites v m layer pos

structure Settings (v : Regs) (m : KernelData) (layer pos : Nat) : Prop where
  dim : word v 12=4096
  heads : memLoad m (model v m+12) 32=32
  bytes : memLoad m (word v 4+240) 64=512
  headsKept : Outside (model v m+12,4) (beforeHeads v m layer pos)
  bytesKept : Outside (word v 4+240,8) (beforeHeads v m layer pos)
  widthKept : Outside (word v 4+8,4) (rowWrites v m layer pos)
  keyKept : Outside (keyAt v m layer pos,16384) (headWrites (word v 4))
  valueKept : Outside (valueAt v m layer pos,16384) (headWrites (word v 4))

structure Installed (v w : Regs) (m n : KernelData) (layer pos : Nat) : Prop where
  sp : word w 4=word v 4
  width : word w 3=128
  bytes : word w 9=512
  cursor : word w 14=0
  count : memLoad n (word v 4+72) 32=0
  groups : memLoad n (word v 4+44) 32=32
  dim : memLoad n (word v 4+276) 32=4096
  residual : memLoad n (word v 4+264) 64=memLoad m (word v 4+64) 64
  layerIndex : memLoad n (word v 4+128) 64=index layer
  key : ∀ i<16384, memByte n (keyAt v m layer pos+BitVec.ofNat 64 i)=memByte m (word v 5+BitVec.ofNat 64 i)
  value : ∀ i<16384, memByte n (valueAt v m layer pos+BitVec.ofNat 64 i)=memByte m (sourceV v m+BitVec.ofNat 64 i)
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- From the end of rotary through entry to head zero, install both cache rows
    at layer*64 MiB + pos*16 KiB and save the layer, width and residual fields. -/
theorem run {v m layer pos} (p : Buffers v m layer pos) (s : Settings v m layer pos) :
    ∃ w n, StepsLe img 131186 (atBlock 40 (b40 π) v m) (atBlock 46 (b46 π) w n) ∧
      Installed v w m n layer pos ∧ KeptBytes m n (beforeHeads v m layer pos ++ headWrites (word v 4)) := by
  obtain ⟨a,k,setup,ra,savedWidth,f⟩ := beginCopies p.origin
  obtain ⟨calls,key,val,source⟩ := p.calls ra f
  obtain ⟨b,t,copies,rows,g⟩ := pair calls
  have writes : copyWrites a k=rowWrites v m layer pos := by
    change ([(word a 4+128,8),(word a 4-8,8),(Site.key.dst a k,16384)] ++ [(word a 4-8,8),(valueRow a k,16384)])=_
    rw [ra.sp,key,val]; rfl
  rw [writes] at g
  have full : KeptBytes m t (beforeHeads v m layer pos) := f.trans g
  have sp := rows.sp.trans ra.sp
  have modelReg := rows.r15.trans ra.model
  have size : word b 12=4096 := (rows.r12.trans (congrArg (Value.get 64) ra.dim)).trans s.dim
  have width : memLoad t (word b 4+8) 32=128 := by
    rw [sp]; exact (g.load_disj (a:=word v 4+8) (n:=32) (p.origin.injective.of_space f.space) p.origin.spill.1 s.widthKept).trans savedWidth
  have read := (⟨by decide,by decide⟩ : Fits 12 4 264).read p.origin.model
  have cfg : memLoad t (word b 15+12) 32=32 := by rw [modelReg]; exact
    (full.load_disj (a:=model v m+12) (n:=32) p.origin.injective read.1 s.headsKept).trans s.heads
  have bytes : memLoad t (word b 4+240) 64=512 := by rw [sp]; exact
    (full.load_disj (a:=word v 4+240) (n:=64) p.origin.injective (p.stack.readAt 240 8 (by decide) (by decide)).1 s.bytesKept).trans s.bytes
  have st := p.stack.ofSpace full.space
  obtain ⟨w,entry,r,h⟩ := heads (sp.symm ▸ st) (modelReg.symm ▸ full.readable read) cfg width bytes size
  let n := headMem t (word b 4) (word b 14)
  change HeadStart b w t n at r
  change KeptBytes t n (headWrites (word b 4)) at h
  rw [sp] at h
  have idx := rows.index; rw [ra.sp,ra.index] at idx
  have idx' : memLoad n (word v 4+128) 64=index layer := by
    apply Eq.trans _ idx
    apply h.load (st.readAt 128 8 (by decide) (by decide)).1
    intro y hy
    simp only [headWrites,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    all_goals dsimp only
    all_goals exact st.apartAt 128 8 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have keyBytes := rows.key; rw [key,ra.key] at keyBytes
  have valueBytes := rows.value; rw [val,source] at valueBytes
  have keySpill : Outside (word v 5,16384) [(word v 4+8,4)] := by
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact p.keyScratch _ (by simp)
  have valueSpill : Outside (sourceV v m,16384) [(word v 4+8,4)] := by
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact p.valueScratch _ (by simp)
  have rx := rows.r14.trans ra.residual
  refine ⟨w,n,((setup.trans copies).trans entry).mono (by decide),⟨r.sp.trans sp,r.width,r.headBytes,r.index,
    sp ▸ r.count,sp ▸ r.groups,sp ▸ r.dim,by simpa only [sp] using r.x.trans rx,idx',?_,?_,r.df.trans (rows.df.trans ra.df),
    r.controls.trans (rows.controls.trans ra.controls)⟩,full.trans h⟩
  · intro i hi
    exact ((rowByte h (p.origin.injective.of_space full.space) p.keyDst.1 s.keyKept i hi).trans (keyBytes i hi)).trans
      (rowByte f p.origin.injective p.key.1 keySpill i hi)
  · intro i hi
    exact ((rowByte h (p.origin.injective.of_space full.space) p.valueDst.1 s.valueKept i hi).trans (valueBytes i hi)).trans
      (rowByte f p.origin.injective p.value.1 valueSpill i hi)

end ProvableZdr.Llama2c.Compute.Forward.Cache
