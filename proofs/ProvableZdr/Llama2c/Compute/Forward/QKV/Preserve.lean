import ProvableZdr.Llama2c.Compute.Forward.QKV.Triple

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Projection (Outside)
private noncomputable abbrev img := Img.image
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

/-- Fields and descriptors that must survive writes before the three
    projections. All addresses and permissions refer to the earlier memory. -/
structure Protect (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) (W : List Range) : Prop where
  pointer : Outside (word v 4+56,8) W
  width : Outside (word v 4+136,4) W
  layerWord : Outside (word v 4+176,8) W
  fields : Outside (model v m,232) W
  descriptor : Outside (word v 5,16) W
  weights : ∀ s, Outside ((matrix s v m layer file q scale).weightDesc,16) W
  group : Outside (Matmul.groupSize Img.place_matmul,4) W

structure Addresses (v a : Regs) (m n : KernelData) (layer : Nat) (file q scale : BitVec 64) : Prop where
  sp : word a 4=word v 4
  desc : word a 5=word v 5
  model : QKV.model a n=QKV.model v m
  matrix : ∀ s, QKV.matrix s a n layer file q scale=QKV.matrix s v m layer file q scale

theorem preserveQuery {v a m n layer file q scale W} (p : QueryInput v m layer file q scale)
    (lock : Protect v m layer file q scale W) (f : KeptBytes m n W)
    (sp : word a 4=word v 4) (desc : word a 5=word v 5) (dim : word a 12=4096) :
    QueryInput a n layer file q scale ∧ Addresses v a m n layer file q scale := by
  have map := p.kernel.injective
  have rd (i bits : Nat) (fit : Fits i (bits/8) 216) := fit.read p.stack.read
  have modelEq : model a n=model v m := by unfold model; rw [sp]; exact f.load_disj map (rd 56 64 ⟨by decide,by decide⟩).1 lock.pointer
  have field (i : Nat) (fit : Fits i 8 232) := lock.fields.field f map p.model (bits:=64) fit
  have matrixEq (s : Site) : matrix s a n layer file q scale=matrix s v m layer file q scale := by
    have weights : memLoad n (model v m+s.weight) 64=memLoad m (model v m+s.weight) 64 := by
      cases s with
      | query => exact field 64 ⟨by decide,by decide⟩
      | key => exact field 72 ⟨by decide,by decide⟩
      | value => exact field 80 ⟨by decide,by decide⟩
    have out : memLoad n (model v m+s.out) 64=memLoad m (model v m+s.out) 64 := by
      cases s with
      | query => exact field 208 ⟨by decide,by decide⟩
      | key => exact field 216 ⟨by decide,by decide⟩
      | value => exact field 224 ⟨by decide,by decide⟩
    unfold matrix; rw [sp,desc,modelEq,weights,out]
  refine ⟨⟨sp.symm ▸ p.stack.ofSpace f.space,modelEq.symm ▸ f.readable p.model,?_,dim,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨sp,desc,modelEq,matrixEq⟩⟩
  · rw [sp]; exact (f.load_disj (a:=word v 4+176) (n:=64) map (rd 176 64 ⟨by decide,by decide⟩).1 lock.layerWord).trans p.layerWord
  · rw [sp]; exact (f.load_disj (a:=word v 4+136) (n:=32) map (rd 136 32 ⟨by decide,by decide⟩).1 lock.width).trans p.width
  · rw [matrixEq]; exact p.kernel.after f lock.descriptor (lock.weights .query) lock.group
  · rw [sp,modelEq]; exact p.saveModel
  · rw [desc,sp]; exact p.saveDesc
  · rw [matrixEq,sp]; exact p.saveWeight
  · rw [sp]; exact p.saveGS
  · rw [sp,matrixEq]; exact p.keepPtr
  · rw [sp,matrixEq]; exact p.keepOffset

theorem preserveOperand {v a m n layer file q scale W keeps} (s : Site) (p : Operand s v m layer file q scale keeps)
    (lock : Protect v m layer file q scale W) (f : KeptBytes m n W) (r : Addresses v a m n layer file q scale) :
    Operand s a n layer file q scale keeps := by
  refine ⟨?_,r.model.symm ▸ p.fields,r.sp.symm ▸ p.width,r.desc.symm ▸ p.desc,?_,p.group⟩
  · rw [r.matrix]; exact p.kernel.after f lock.descriptor (lock.weights s) lock.group
  · rw [r.matrix]; exact p.descriptor

theorem Addresses.queryWrites {v a m n layer file q scale} (r : Addresses v a m n layer file q scale) :
    QKV.queryWrites a n layer file q scale=QKV.queryWrites v m layer file q scale := by unfold QKV.queryWrites; rw [r.sp,r.matrix]

theorem Addresses.throughKey {v a m n layer file q scale} (r : Addresses v a m n layer file q scale) :
    QKV.throughKey a n layer file q scale=QKV.throughKey v m layer file q scale := by unfold QKV.throughKey; rw [r.queryWrites,r.matrix]

theorem Addresses.writes {v a m n layer file q scale} (r : Addresses v a m n layer file q scale) :
    QKV.writes a n layer file q scale=QKV.writes v m layer file q scale := by unfold QKV.writes; rw [r.throughKey,r.matrix]

end ProvableZdr.Llama2c.Compute.Forward.QKV
