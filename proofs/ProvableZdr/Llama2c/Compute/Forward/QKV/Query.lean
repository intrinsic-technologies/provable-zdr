import ProvableZdr.Llama2c.Compute.Forward.QKV.Sites
import ProvableZdr.Llama2c.Musl.Fmt.Region

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def delta (layer : Nat) := BitVec.ofNat 64 (16*layer)
def model (v : Regs) (m : KernelData) := memLoad m (word v 4+56) 64
def matrix (s : Site) (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Matrix :=
  ⟨s.kind,layer,file,q,scale,word v 5,memLoad m (model v m+s.weight) 64+delta layer,
    memLoad m (model v m+s.out) 64,word v 4⟩

def queryWrites (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) :=
  Site.query.saves (word v 4) ++ (matrix .query v m layer file q scale).writes

structure QueryInput (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Prop where
  stack : Musl.Fmt.Region m (word v 4) 216
  model : Readable m (QKV.model v m) 232
  layerWord : memLoad m (word v 4+176) 64=BitVec.ofNat 64 layer
  dim : word v 12=4096
  width : memLoad m (word v 4+136) 32=4096
  kernel : MemoryPre img.code Img.place_matmul m (matrix .query v m layer file q scale)
  saveModel : Outside (QKV.model v m,232) [(word v 4+112,8)]
  saveDesc : Outside (word v 5,16) (Site.query.saves (word v 4))
  saveWeight : Outside ((matrix .query v m layer file q scale).weightDesc,16) (Site.query.saves (word v 4))
  saveGS : Outside (Matmul.groupSize Img.place_matmul,4) (Site.query.saves (word v 4))
  keepPtr : Outside (word v 4+112,8) (matrix .query v m layer file q scale).writes
  keepOffset : Outside (word v 4+208,8) (matrix .query v m layer file q scale).writes

structure First (v a : Regs) (m n : KernelData) (layer : Nat) : Prop where
  sp : word a 4=word v 4
  query : word a 3=memLoad m (model v m+208) 64
  descriptor : word a 5=word v 5
  dim : word a 12=4096
  model : word a 13=QKV.model v m
  residual : word a 14=word v 14
  offset : word a 15=delta layer
  savedPtr : memLoad n (word v 4+112) 64=word v 5
  savedOffset : memLoad n (word v 4+208) 64=delta layer
  controls : savedControls a=savedControls v

/-- Execute the query matrix for the layer in the original counter word.
    The descriptor and its 16-byte layer displacement survive the linked call. -/
theorem query {v m layer file q scale} (p : QueryInput v m layer file q scale) (mx : MxcsrMasked v) :
    ∃ a n, StepsLe img 33615932 (atBlock 28 (b28 π) v m) (atBlock 29 (b29 π) a n) ∧
      First v a m n layer ∧ KeptBytes m n (queryWrites v m layer file q scale) := by
  have offset : Site.query.offset v m=delta layer := by
    change memLoad m (word v 4+176) 64 <<< 4=_; rw [p.layerWord,BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 4=BitVec.ofNat 64 16 by rfl,← BitVec.ofNat_mul,Nat.mul_comm]; rfl
  have spill := KeptBytes.store m (word v 4+112) (word v 5)
  have field (i : Nat) (fit : Fits i 8 232) := p.saveModel.field spill p.kernel.injective p.model (bits:=64) fit
  have eq : Site.query.matrix v m layer file q scale=matrix .query v m layer file q scale := by
    change (⟨_,_,_,_,_,word v 5,memLoad (Site.query.fields v m) (model v m+64) 64+Site.query.offset v m,
      memLoad (Site.query.fields v m) (model v m+208) 64,word v 4⟩ : Matrix)=_
    rw [offset,show memLoad (Site.query.fields v m) (model v m+64) 64=_ from field 64 ⟨by decide,by decide⟩,
      show memLoad (Site.query.fields v m) (model v m+208) 64=_ from field 208 ⟨by decide,by decide⟩]; rfl
  have setup : Setup .query v m := ⟨p.stack.read,(fun _ => ⟨p.stack.writeAt 112 8 (by decide) (by decide),
    p.stack.writeAt 208 8 (by decide) (by decide)⟩),p.model,by rw [p.dim]; rfl,fun h => False.elim (h rfl)⟩
  obtain ⟨w,n,go,sp,r,f,g⟩ := run .query setup (eq.symm ▸ p.kernel) (by rw [eq]; exact p.saveDesc)
    (by rw [eq]; exact p.saveWeight) p.saveGS mx
  rw [eq] at r f g
  have saved := Site.query.spill v m
  have ptr : memLoad (Site.query.caller v m) (word v 4+112) 64=word v 5 :=
    ((p.stack.store (word v 4+112) (word v 5)).load_store_apart 112 208 (r:=64) (Site.query.offset v m)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (p.stack.load_store_self 112 (by decide) (by decide) (by decide) (by decide) (word v 5))
  have displacement : memLoad (Site.query.caller v m) (word v 4+208) 64=delta layer :=
    ((p.stack.store (word v 4+112) (word v 5)).load_store_self 208 (by decide) (by decide)
      (by decide) (by decide) (Site.query.offset v m)).trans offset
  exact ⟨w,n,go,⟨sp,r.bx,r.bp,r.dim.trans p.dim,r.model,r.residual,r.offset.trans offset,
    (g.load_disj (a:=word v 4+112) (n:=64) (p.kernel.injective.of_space saved.space)
      (p.stack.readAt 112 8 (by decide) (by decide)).1 p.keepPtr).trans ptr,
    (g.load_disj (a:=word v 4+208) (n:=64) (p.kernel.injective.of_space saved.space)
      (p.stack.readAt 208 8 (by decide) (by decide)).1 p.keepOffset).trans displacement,r.controls⟩,f⟩

end ProvableZdr.Llama2c.Compute.Forward.QKV
