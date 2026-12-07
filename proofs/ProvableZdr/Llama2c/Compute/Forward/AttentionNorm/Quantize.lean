import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Fields
import ProvableZdr.Llama2c.Compute.Forward.Quantization.Sites

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)
open RMSNorm.Root (π lookup)
private noncomputable abbrev img := Img.image
private abbrev site := Quantization.Site.qkv

def normWrites (v : Regs) := writes (word v 4) ++ [(word v 3,16384)]
def preparedWrites (v : Regs) (pos : Nat) :=
  normWrites v ++ (prepSlots v pos).map (Slot.range (word v 4))
def quantLayout (v : Regs) (m : KernelData) (q s : BitVec 64) : Quantization.Layout :=
  ⟨word v 4,word v 3,memLoad m (word v 4+112) 64,q,s,4096⟩
def setupWrites (sp : BitVec 64) : List Range := [(sp+8,4),(sp-8,8)]
def fieldOffsets : List (Nat × Nat) := [(16,64),(144,64),(200,64),(184,64),(256,64),(160,64),(192,32),(196,32)]

structure QuantInput (v : Regs) (m : KernelData) (pos : Nat) (q s : BitVec 64) : Prop where
  stack : Musl.Fmt.Region m (word v 4) 276
  release : pos<512
  position : word v 13=BitVec.ofNat 64 pos
  stackPosition : memLoad m (word v 4+76) 32=BitVec.ofNat 32 pos
  keepPosition : Outside (word v 4+76,4) (preparedWrites v pos ++ (setupWrites (word v 4) ++ (quantLayout v m q s).writes))
  count : memLoad m (word v 4+88) 32=BitVec.ofNat 32 (pos+1)
  countApart : Outside (word v 4+88,4) (normWrites v)
  dimApart : Outside (word v 4+92,4) (normWrites v)
  ptrApart : Outside (word v 4+112,8) (preparedWrites v pos)
  space : Quantization.Space img.code Img.place_quantize m (quantLayout v m q s)
  descriptor : Outside ((quantLayout v m q s).descriptor,16) (preparedWrites v pos ++ setupWrites (word v 4))
  group : Outside (Quantize.groupSize Img.place_quantize,4) (preparedWrites v pos ++ setupWrites (word v 4))
  keepFields : ∀ i bits, (i,bits)∈fieldOffsets →
    Outside (word v 4+BitVec.ofNat 64 i,bits/8) (setupWrites (word v 4) ++ (quantLayout v m q s).writes)
  headWidth : (word v 11).setWidth 32=128
  keepWidth : Outside (word v 4+8,4) ([(word v 4-8,8)] ++ (quantLayout v m q s).writes)

structure QueryReady (v w : Regs) (m n : KernelData) (pos : Nat) : Prop where
  sp : word w 4=word v 4
  input : word w 3=word v 3
  ptr : word w 5=memLoad m (word v 4+112) 64
  dim : word w 12=4096
  position : word w 13=word v 13
  residual : word w 14=word v 14
  r15 : word w 15=word v 15
  width : memLoad n (word v 4+8) 32=128
  fields : Fields (word v 4) v pos n
  stackPosition : memLoad n (word v 4+76) 32=BitVec.ofNat 32 pos
  savedPosition : memLoad n (word v 4+256) 64=BitVec.ofNat 64 pos
  savedCount : memLoad n (word v 4+144) 64=BitVec.ofNat 64 (pos+1)
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- From the attention squared-norm sum, run the reciprocal, packed scale,
    layer spills and linked QKV quantizer. Each saved field refers to its
    original caller operand and survives the quantizer's output stores. -/
theorem quantize {v m pos q s} (p : Input v m) (u : QuantInput v m pos q s) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 222778 (atBlock 13 (b13 π) v m) (atBlock 28 (b28 π) w n) ∧
      QueryReady v w m n pos ∧ KeptBytes m n (preparedWrites v pos ++ (setupWrites (word v 4) ++ (quantLayout v m q s).writes)) := by
  obtain ⟨a,k,norm,r,_,f⟩ := normalize p mx
  have inj := p.call.injective
  have read (i bits : Nat) (fit : Fits i (bits/8) 276) := fit.read u.stack.read
  have dim : memLoad k (word a 4+92) 32=4096 := by
    rw [r.sp]; exact (f.load_disj (a:=word v 4+92) (n:=32) inj (read 92 32 ⟨by decide,by decide⟩).1 u.dimApart).trans p.dim
  have count : memLoad k (word a 4+88) 32=BitVec.ofNat 32 (pos+1) := by
    rw [r.sp]; exact (f.load_disj (a:=word v 4+88) (n:=32) inj (read 88 32 ⟨by decide,by decide⟩).1 u.countApart).trans u.count
  have stk : Musl.Fmt.Region k (word a 4) 264 := by
    rw [r.sp]; simpa using (u.stack.ofSpace f.space).sub 0 264 (by decide) (by decide)
  obtain ⟨b,prep,rb,g⟩ := prepare stk dim count
  let t := Slot.record (word a 4) k (prepSlots a pos)
  have sp := rb.sp.trans r.sp
  have ranges : (prepSlots a pos).map (Slot.range (word a 4))=(prepSlots v pos).map (Slot.range (word v 4)) := by rw [r.sp]; rfl
  rw [ranges] at g
  have frame : KeptBytes m t (preparedWrites v pos) := f.trans g
  have values : Fields (word v 4) v pos t := r.sp ▸ (prepFields stk u.release).of_held r
  have ptr : site.descriptor b t=memLoad m (word v 4+112) 64 := by
    change memLoad t (word b 4+112) 64=_; rw [sp]
    exact frame.load_disj inj (read 112 64 ⟨by decide,by decide⟩).1 u.ptrApart
  have dst := rb.out.trans r.kept.1
  have layout : site.layout b t q s=quantLayout v m q s := by
    change (⟨word b 4,word b 3,site.descriptor b t,q,s,4096⟩ : Quantization.Layout)=_
    rw [sp,dst,ptr]; rfl
  have spill : site.setupWrites b=setupWrites (word v 4) := by change setupWrites (word b 4)=_; rw [sp]
  have wr := frame.writable (u.stack.writeAt 8 4 (by decide) (by decide))
  have ready : Quantization.Setup site b t := ⟨sp.symm ▸ frame.readable u.stack.read,by change (word b 12).setWidth 32=4096; rw [rb.dim]; rfl,
    fun _ => sp.symm ▸ wr,fun h => by cases h⟩
  obtain ⟨w,n,quant,rsp,live,h,fromSpill⟩ := Quantization.run site ready
    (layout.symm ▸ u.space.after frame (fun _ hx => u.descriptor _ (List.mem_append_left _ hx))
      (fun _ hx => u.group _ (List.mem_append_left _ hx)))
    (by rw [ptr,spill]; exact fun _ hx => u.descriptor _ (List.mem_append_right _ hx))
    (by rw [spill]; exact fun _ hx => u.group _ (List.mem_append_right _ hx))
    (MxcsrMasked.of_saved (rb.controls.trans r.kept.2.2.2.2.2.2) mx)
  rw [layout,spill] at h
  rw [layout,sp] at fromSpill
  have reads (i bits : Nat) (mem : (i,bits)∈fieldOffsets) (fit : Fits i (bits/8) 276) :=
    h.load_disj (a:=word v 4+BitVec.ofNat 64 i) (n:=bits) (inj.of_space frame.space) (read i bits fit).1 (u.keepFields i bits mem)
  have finalFields : Fields (word v 4) v pos n :=
    ⟨(reads 16 64 (by decide) ⟨by decide,by decide⟩).trans values.stride,(reads 144 64 (by decide) ⟨by decide,by decide⟩).trans values.count,
     (reads 200 64 (by decide) ⟨by decide,by decide⟩).trans values.displacement,(reads 184 64 (by decide) ⟨by decide,by decide⟩).trans values.index,
     (reads 256 64 (by decide) ⟨by decide,by decide⟩).trans values.position,(reads 160 64 (by decide) ⟨by decide,by decide⟩).trans values.packedBytes,
     (reads 192 32 (by decide) ⟨by decide,by decide⟩).trans values.bound,(reads 196 32 (by decide) ⟨by decide,by decide⟩).trans values.divisor⟩
  have wid : (word b 9).setWidth 32=128 := by rw [rb.headWidth,r.r11,u.headWidth]; rfl
  change KeptBytes (memStore t (word b 4+8) ((word b 9).setWidth 32)) n _ at fromSpill
  rw [sp,wid] at fromSpill
  have save := KeptBytes.store t (word v 4+8) (128 : BitVec 32)
  have width := (fromSpill.load_disj (a:=word v 4+8) (n:=32) (inj.of_space (frame.trans save).space) wr.1 u.keepWidth).trans
    (memLoad_memStore_kernel img.code t _ (by decide) (by decide) (128 : BitVec 32) wr)
  have position := ((frame.trans h).load_disj (a:=word v 4+76) (n:=32) inj (read 76 32 ⟨by decide,by decide⟩).1 u.keepPosition).trans u.stackPosition
  have count64 : memLoad n (word v 4+144) 64=BitVec.ofNat 64 (pos+1) := by rw [finalFields.count,u.position,BitVec.ofNat_add]; rfl
  have path := (norm.trans prep).trans quant
  exact ⟨w,n,path.mono (by decide : 8252+14+(48+3351*(4096/64))≤222778),
    ⟨rsp.trans sp,live.bx.trans dst,live.bp.trans ptr,live.width.trans rb.dim,live.r13.trans (rb.pos.trans r.kept.2.2.2.1),
      live.x.trans (rb.x.trans r.kept.2.2.2.2.1),live.r15.trans (rb.r15.trans r.kept.2.2.2.2.2.1),width,finalFields,position,finalFields.position.trans u.position,count64,
      Basic.Direction.steps Basic.Direction.frozen lookup (b:=13) (body:=b13 π) rfl path,live.controls.trans (rb.controls.trans r.kept.2.2.2.2.2.2)⟩,frame.trans h⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
