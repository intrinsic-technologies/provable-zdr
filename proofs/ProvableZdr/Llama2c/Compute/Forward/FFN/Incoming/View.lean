import ProvableZdr.Llama2c.Compute.Forward.Heads.FromReduction
import ProvableZdr.Llama2c.Compute.Forward.FFN.Dispatch

namespace ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Heads.Layer
set_option maxRecDepth 18000

def observed : List (Nat × Nat) :=
  [(112,64),(128,64),(192,32),(208,64),(264,64),(200,64),(224,64),(272,32),(248,64),(92,32),(176,64),(184,64),(216,64)]

/-- Equal addresses and scalar metadata suffice to transport the rest of the
    layer. Vector contents at the two states may differ at every element. -/
structure View (v a : Regs) (m n : KernelData) : Prop where
  sp : word a 4=word v 4
  model : Scores.model a n=Scores.model v m
  field : ∀ i bits, Fits i (bits/8) 264 → memLoad n (Scores.model a n+BitVec.ofNat 64 i) bits=memLoad m (Scores.model v m+BitVec.ofNat 64 i) bits
  slot : ∀ i bits, (i,bits)∈observed → memLoad n (word a 4+BitVec.ofNat 64 i) bits=memLoad m (word v 4+BitVec.ofNat 64 i) bits

section
variable {v a : Regs} {m n : KernelData} (r : View v a m n)
include r

theorem View.headWrites (pos more i : Nat) : writesFrom a n pos more i=writesFrom v m pos more i := by
  have table : Scores.table a n=Scores.table v m := r.field 232 64 ⟨by decide,by decide⟩
  have out : memLoad n (Scores.model a n+144) 64=memLoad m (Scores.model v m+144) 64 := r.field 144 64 ⟨by decide,by decide⟩
  induction more generalizing i with
  | zero => rfl
  | succ more ih =>
    simp only [writesFrom,stepWrites,footprint,Scores.headRow,output,r.sp,table,out,ih]

theorem View.qLayout (q s : BitVec 64) : qLayout a n q s=qLayout v m q s := by
  have out : memLoad n (Scores.model a n+144) 64=memLoad m (Scores.model v m+144) 64 := r.field 144 64 ⟨by decide,by decide⟩
  have desc : memLoad n (word a 4+112) 64=memLoad m (word v 4+112) 64 := r.slot 112 64 (by decide)
  unfold Heads.Layer.qLayout; rw [out,desc,r.sp]

theorem View.matrix (layer : Nat) (file q s : BitVec 64) : matrix a n layer file q s=matrix v m layer file q s := by
  have desc : memLoad n (word a 4+112) 64=memLoad m (word v 4+112) 64 := r.slot 112 64 (by decide)
  have off : memLoad n (word a 4+208) 64=memLoad m (word v 4+208) 64 := r.slot 208 64 (by decide)
  have wt : memLoad n (Scores.model a n+88) 64=memLoad m (Scores.model v m+88) 64 := r.field 88 64 ⟨by decide,by decide⟩
  have out : memLoad n (Scores.model a n+152) 64=memLoad m (Scores.model v m+152) 64 := r.field 152 64 ⟨by decide,by decide⟩
  unfold Heads.Layer.matrix; rw [desc,off,wt,out,r.sp]

theorem View.x : memLoad n (word a 4+264) 64=memLoad m (word v 4+264) 64 := r.slot 264 64 (by decide)
theorem View.ptr : memLoad n (word a 4+112) 64=memLoad m (word v 4+112) 64 := r.slot 112 64 (by decide)
theorem View.out : normOutput a n=normOutput v m := r.field 144 64 ⟨by decide,by decide⟩
theorem View.weights (layer : Nat) : normWeights a n layer=normWeights v m layer :=
  congrArg (·+offset layer) (r.field 56 64 ⟨by decide,by decide⟩)
theorem View.mat (site : Projection.Hidden.Site) (layer : Nat) (file q s : BitVec 64) :
    mat site a n layer file q s=mat site v m layer file q s := by
  have off : memLoad n (word a 4+208) 64=memLoad m (word v 4+208) 64 := r.slot 208 64 (by decide)
  have wt : memLoad n (Scores.model a n+site.weightField) 64=memLoad m (Scores.model v m+site.weightField) 64 := by
    cases site with
    | gate => exact r.field 96 64 ⟨by decide,by decide⟩
    | up => exact r.field 112 64 ⟨by decide,by decide⟩
  have out : memLoad n (Scores.model a n+site.outputField) 64=memLoad m (Scores.model v m+site.outputField) 64 := by
    cases site with
    | gate => exact r.field 160 64 ⟨by decide,by decide⟩
    | up => exact r.field 168 64 ⟨by decide,by decide⟩
  unfold FFN.mat; rw [r.ptr,off,wt,out,r.sp]

theorem View.downLayout (hq hs : BitVec 64) : downLayout a n hq hs=downLayout v m hq hs := by
  have gate : memLoad n (Scores.model a n+160) 64=memLoad m (Scores.model v m+160) 64 := r.field 160 64 ⟨by decide,by decide⟩
  have ptr : memLoad n (word a 4+224) 64=memLoad m (word v 4+224) 64 := r.slot 224 64 (by decide)
  unfold FFN.downLayout; rw [gate,ptr,r.sp]

theorem View.downMatrix (layer : Nat) (file hq hs : BitVec 64) : downMatrix a n layer file hq hs=downMatrix v m layer file hq hs := by
  have ptr : memLoad n (word a 4+224) 64=memLoad m (word v 4+224) 64 := r.slot 224 64 (by decide)
  have off : memLoad n (word a 4+208) 64=memLoad m (word v 4+208) 64 := r.slot 208 64 (by decide)
  have wt : memLoad n (Scores.model a n+104) 64=memLoad m (Scores.model v m+104) 64 := r.field 104 64 ⟨by decide,by decide⟩
  unfold FFN.downMatrix; rw [ptr,off,wt,r.out,r.sp]

end
end ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
