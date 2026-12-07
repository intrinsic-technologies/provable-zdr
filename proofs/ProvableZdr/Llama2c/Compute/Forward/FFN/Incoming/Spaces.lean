import ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming.Frames

namespace ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Heads.Layer
open Projection (Outside)
private noncomputable abbrev img := Img.image
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

/-- The input and weight descriptors and global group size stay readable
    with their original pointer values through the cache installation. -/
structure Protect (v : Regs) (m : KernelData) (layer : Nat) (file q s hq hs : BitVec 64) (W : List Range) : Prop where
  desc : Outside (memLoad m (word v 4+112) 64,16) W
  hidden : Outside (memLoad m (word v 4+224) 64,16) W
  group : Outside (Matmul.groupSize Img.place_matmul,4) W
  quantGroup : Outside (Quantize.groupSize Img.place_quantize,4) W
  projection : Outside ((matrix v m layer file q s).weightDesc,16) W
  pair : ∀ site, Outside ((mat site v m layer file q s).weightDesc,16) W
  down : Outside ((downMatrix v m layer file hq hs).weightDesc,16) W

section
variable {v a : Regs} {m n : KernelData} {pos layer : Nat} {file q s hq hs : BitVec 64} {W : List Range}
variable (r : View v a m n) (f : KeptBytes m n W)
include r f

theorem quantizer (p : Quantizer v m q s pos) (desc : Outside (memLoad m (word v 4+112) 64,16) W)
    (gs : Outside (Quantize.groupSize Img.place_quantize,4) W) : Quantizer a n q s pos := by
  constructor <;> simp only [r.qLayout,r.headWrites,r.sp]
  · exact p.space.after f desc gs
  · exact p.desc
  · exact p.group
  · exact p.descCall
  · exact p.groupCall
  · exact p.afterSpill

theorem projector (p : Projector v m pos layer file q s) (lock : Protect v m layer file q s hq hs W) :
    Projector a n pos layer file q s := by
  refine ⟨(r.slot 128 64 (by decide)).trans p.cacheLayer,?_,(r.slot 192 32 (by decide)).trans p.count,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [r.matrix,r.beforeMatmul,r.x]
  all_goals try simp only [r.model,r.sp]
  · exact p.kernel.after f lock.desc lock.projection lock.group
  · exact p.inputDesc
  · exact p.weights
  · exact p.group
  · exact p.layerSlot
  · exact p.boundSlot
  · exact p.descriptor
  · exact f.readable p.projected
  · exact f.readable p.x
  · exact f.writable p.write
  · exact p.separate
  · exact p.stackApart

omit f in
theorem fields (p : Fields v m pos layer file q s) : Fields a n pos layer file q s := by
  constructor <;> simp only [r.sp,r.projected,r.model]
  · exact p.model
  · exact p.descriptor

theorem scale (p : ScaleInput v m pos layer file q s) : ScaleInput a n pos layer file q s := by
  refine ⟨?_,(r.slot 200 64 (by decide)).trans p.layerOffset,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [r.beforeScale,r.weights,r.out,r.x]
  all_goals try simp only [r.sp]
  · have t := p.root.call
    exact ⟨⟨f.readable t.slot,f.writable t.save,f.readable t.retRead,f.writable t.push,Apart.of_space' f.space t.distinct⟩,
      f.readable p.root.eps,f.readable p.root.one,f.readable p.root.divisor⟩
  · exact p.offsetApart
  · exact p.boundApart
  · exact f.readable p.weights
  · exact f.writable p.out
  · exact p.weightApart
  · exact p.residualApart

omit f in
theorem quantFields (p : QuantFields v m pos layer file q s) : QuantFields a n pos layer file q s := by
  constructor <;> simp only [r.sp,r.normalized,r.qLayout]
  · exact p.ptr
  · exact p.descriptor
  · exact p.group

theorem matrices {span : List Range} (p : Matrices v m layer file q s span) (lock : Protect v m layer file q s hq hs W) :
    Matrices a n layer file q s span := by
  refine ⟨(r.slot 272 32 (by decide)).trans p.count,?_,?_,?_,?_,?_,?_,?_,?_,p.group,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [r.ptr,r.mat]
  all_goals try simp only [r.model,r.sp]
  · exact p.modelSlot
  · exact p.offsetSlot
  · exact p.countSlot
  · exact p.model
  · exact p.spillModel
  · exact fun site => (p.forEach site).after f lock.desc (lock.pair site) lock.group
  · exact p.desc
  · exact p.weights
  · exact p.gateInput
  · exact p.gateWeights
  · exact p.gateGroup
  · exact p.upModel
  · exact p.upInput
  · exact p.upWeights
  · exact p.upGroup
  · exact p.stackApart

theorem activation {g u} (p : SwiGLU.ProductSpace v m g u) : SwiGLU.ProductSpace a n g u := by
  refine ⟨r.sp.symm ▸ p.calls.kept f,(r.slot 248 64 (by decide)).trans p.count,?_,?_,f.readable p.one,
    r.sp.symm ▸ f.writable p.stack,f.readable p.first,f.readable p.second,?_⟩
  · rw [r.sp,r.pair]; exact p.countKept
  · rw [r.sp,r.pair]; exact p.savedKept
  · rw [r.sp]; exact fun x hx => Apart.of_space' f.space (p.separated x hx)

end
end ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
