import ProvableZdr.Llama2c.Compute.Forward.QKV.Query

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def throughKey (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) :=
  queryWrites v m layer file q scale ++ (matrix .key v m layer file q scale).writes
def writes (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) :=
  throughKey v m layer file q scale ++ (matrix .value v m layer file q scale).writes

structure Operand (s : Site) (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) (W : List Range) : Prop where
  kernel : MemoryPre img.code Img.place_matmul m (matrix s v m layer file q scale)
  fields : Outside (model v m,232) W
  width : Outside (word v 4+136,4) W
  desc : Outside (word v 5,16) W
  descriptor : Outside ((matrix s v m layer file q scale).weightDesc,16) W
  group : Outside (Matmul.groupSize Img.place_matmul,4) W

private theorem prepare (s : Site) (kv : s≠.query) {v m a n layer file q scale W}
    (p : QueryInput v m layer file q scale) (o : Operand s v m layer file q scale W) (f : KeptBytes m n W)
    (sp : word a 4=word v 4) (dim : word a 12=4096) (modelReg : word a 13=model v m) (off : word a 15=delta layer)
    (inputWord : memLoad n (word v 4+112) 64=word v 5) :
    Setup s a n ∧ s.matrix a n layer file q scale=matrix s v m layer file q scale ∧
      MemoryPre img.code Img.place_matmul n (matrix s v m layer file q scale) := by
  have modelEq : s.model a n=model v m := by cases s <;> first | contradiction | exact modelReg
  have ptr : s.input a n=word v 5 := by
    cases s <;> first | contradiction | (change memLoad n (word a 4+112) 64=_; rw [sp]; exact inputWord)
  have deltaEq : s.offset a n=delta layer := by cases s <;> first | contradiction | exact off
  have fields : s.fields a n=n := by cases s <;> first | contradiction | rfl
  have load (i : Nat) (fit : Fits i 8 232) := o.fields.field f p.kernel.injective p.model (bits:=64) fit
  have raw (field : BitVec 64) (i : Nat) (addr : field=BitVec.ofNat 64 i) (fit : Fits i 8 232) :
      memLoad n (model v m+field) 64=memLoad m (model v m+field) 64 := by rw [addr]; exact load i fit
  have w : memLoad n (model v m+s.weight) 64=memLoad m (model v m+s.weight) 64 := by
    cases s <;> first | contradiction | exact raw _ 72 rfl ⟨by decide,by decide⟩ | exact raw _ 80 rfl ⟨by decide,by decide⟩
  have out : memLoad n (model v m+s.out) 64=memLoad m (model v m+s.out) 64 := by
    cases s <;> first | contradiction | exact raw _ 216 rfl ⟨by decide,by decide⟩ | exact raw _ 224 rfl ⟨by decide,by decide⟩
  refine ⟨⟨sp.symm ▸ f.readable p.stack.read,(fun h => False.elim (kv h)),modelEq.symm ▸ f.readable p.model,
    by rw [dim]; rfl,?_⟩,?_,o.kernel.after f o.desc o.descriptor o.group⟩
  · intro _; rw [sp]; exact (f.load_disj (a:=word v 4+136) (n:=32) p.kernel.injective
      (p.stack.readAt 136 4 (by decide) (by decide)).1 o.width).trans p.width
  · unfold Site.matrix; rw [ptr,fields,modelEq,deltaEq,w,out,sp]; rfl

structure Triple (v w : Regs) (m n : KernelData) (layer : Nat) : Prop where
  sp : word w 4=word v 4
  query : word w 3=memLoad m (model v m+208) 64
  key : word w 5=memLoad m (model v m+216) 64
  dim : word w 12=4096
  model : word w 13=QKV.model v m
  residual : word w 14=word v 14
  valueDescriptor : word w 15=memLoad m (QKV.model v m+80) 64+delta layer
  savedWidth : memLoad n (word v 4+8) 32=128
  savedPtr : memLoad n (word v 4+112) 64=word v 5
  savedOffset : memLoad n (word v 4+208) 64=delta layer
  controls : savedControls w=savedControls v

/-- Run all three release Q/K/V matrix multiplies from the query call site.
    All descriptors and buffer permissions refer to memory before the first call. -/
theorem triple {v m layer file q scale} (p : QueryInput v m layer file q scale)
    (key : Operand .key v m layer file q scale (queryWrites v m layer file q scale))
    (value : Operand .value v m layer file q scale (throughKey v m layer file q scale))
    (keepPtr : Outside (word v 4+112,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes))
    (keepOffset : Outside (word v 4+208,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes))
    (width : memLoad m (word v 4+8) 32=128) (keepWidth : Outside (word v 4+8,4) (writes v m layer file q scale)) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 100847796 (atBlock 28 (b28 π) v m) (atBlock 31 (b31 π) w n) ∧
      Triple v w m n layer ∧ KeptBytes m n (writes v m layer file q scale) := by
  obtain ⟨a,k,query,ra,f⟩ := query p mx
  obtain ⟨set,eq,mem⟩ := prepare .key (by decide) p key f ra.sp ra.dim ra.model ra.offset ra.savedPtr
  have empty {b : Range} : Outside b [] := by intro _ h; contradiction
  obtain ⟨b,t,key,bs,rb,_,g⟩ := run .key set (eq.symm ▸ mem) empty empty empty (MxcsrMasked.of_saved ra.controls mx)
  change KeptBytes k t _ at g
  rw [eq] at g rb
  have mid : KeptBytes m t (throughKey v m layer file q scale) := f.trans g
  have ptr : memLoad t (word v 4+112) 64=word v 5 := (g.load_disj (a:=word v 4+112) (n:=64)
    (p.kernel.injective.of_space f.space) (p.stack.readAt 112 8 (by decide) (by decide)).1 (fun y hy => keepPtr y (List.mem_append_left _ hy))).trans ra.savedPtr
  have sp := bs.trans ra.sp
  have model_ := rb.model.trans ra.model
  have dim := rb.dim.trans ra.dim
  have offset : word b 15=delta layer := rb.offset.trans ra.offset
  obtain ⟨setV,eqV,memV⟩ := prepare .value (by decide) p value mid sp dim model_ offset ptr
  obtain ⟨w,n,val,ws,rw',_,h⟩ := run .value setV (eqV.symm ▸ memV) empty empty empty
    (MxcsrMasked.of_saved (rb.controls.trans ra.controls) mx)
  change KeptBytes t n _ at h
  rw [eqV] at rw' h
  have total : KeptBytes m n (writes v m layer file q scale) := mid.trans h
  have size := (total.load_disj (a:=word v 4+8) (n:=32) p.kernel.injective (p.stack.readAt 8 4 (by decide) (by decide)).1 keepWidth).trans width
  have savedPtr := ((g.trans h).load_disj (a:=word v 4+112) (n:=64) (p.kernel.injective.of_space f.space)
    (p.stack.readAt 112 8 (by decide) (by decide)).1 keepPtr).trans ra.savedPtr
  have slot := ((g.trans h).load_disj (a:=word v 4+208) (n:=64) (p.kernel.injective.of_space f.space)
    (p.stack.readAt 208 8 (by decide) (by decide)).1 keepOffset).trans ra.savedOffset
  exact ⟨w,n,(query.trans key).trans val,⟨ws.trans sp,rw'.bx.trans (rb.bx.trans ra.query),rw'.bp.trans rb.bp,
    rw'.dim.trans dim,rw'.model.trans model_,rw'.residual.trans (rb.residual.trans ra.residual),rw'.offset,size,savedPtr,slot,
    rw'.controls.trans (rb.controls.trans ra.controls)⟩,total⟩

end ProvableZdr.Llama2c.Compute.Forward.QKV
