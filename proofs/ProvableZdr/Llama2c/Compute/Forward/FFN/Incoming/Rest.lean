import ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming.Spaces

namespace ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Heads.Layer
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 18000

section
variable {v a : Regs} {m n : KernelData} {layer : Nat} {file q s hq hs : BitVec 64} {W span : List Range}
variable (r : View v a m n) (f : KeptBytes m n W)
include r f

theorem down (p : DownInput v m hq hs span) (lock : Protect v m layer file q s hq hs W) :
    DownInput a n hq hs span := by
  constructor <;> first | simp only [r.downLayout,r.sp] | skip
  · exact p.space.after f lock.hidden lock.quantGroup
  · exact p.ptr
  · exact p.count
  · exact p.desc
  · exact p.group
  · exact p.descCall
  · exact p.groupCall
  · exact p.saved

theorem downProjection (p : DownProjection v m (downMatrix v m layer file hq hs) span)
    (lock : Protect v m layer file q s hq hs W) : DownProjection a n (downMatrix a n layer file hq hs) span := by
  rw [r.downMatrix]
  refine ⟨p.kernel.after f lock.hidden lock.down lock.group,p.desc,p.weight,p.group,r.model.symm ▸ p.model,
    r.sp.symm ▸ p.slots,(r.slot 92 32 (by decide)).trans p.dim,f.readable p.output,?_,r.sp.symm ▸ p.caller,?_⟩
  · rw [r.x]; exact p.apart
  · rw [r.x,r.sp]; exact Apart.of_space' f.space p.widthApart

theorem counter (p : CounterInput v m layer span) : CounterInput a n layer span := by
  have model : Layers.transformer a n=Layers.transformer v m := r.model
  have layers := r.field 8 32 ⟨by decide,by decide⟩
  refine ⟨⟨p.initial.range,r.sp.symm ▸ f.readable p.initial.frame,r.sp.symm ▸ f.writable p.initial.write,
    (r.slot 176 64 (by decide)).trans p.initial.layerWord,model.symm ▸ f.readable p.initial.config,layers.trans p.initial.layers,
    by rw [r.sp]; exact Apart.of_space' f.space p.initial.separateFrame,
    by rw [model,r.sp]; exact Apart.of_space' f.space p.initial.separateConfig⟩,
    (r.slot 184 64 (by decide)).trans p.offset,(r.slot 216 64 (by decide)).trans p.stride,
    r.sp.symm ▸ p.countKept,r.sp.symm ▸ p.ptrKept,r.sp.symm ▸ p.strideKept,r.model.symm ▸ p.configKept⟩

end

/-- All projection, residual and FFN conditions, expressed using the stack
    and transformer fields at a specified reference store. -/
structure Body (v : Regs) (m : KernelData) (pos layer : Nat) (file q s hq hs : BitVec 64) : Prop where
  quant : Quantizer v m q s pos
  projection : Projector v m pos layer file q s
  fields : Fields v m pos layer file q s
  normalization : ScaleInput v m pos layer file q s
  quantFields : QuantFields v m pos layer file q s
  matrices : Matrices v m layer file q s (hiddenWrites v m pos layer file q s)
  activation : SwiGLU.ProductSpace v m (mat .gate v m layer file q s) (mat .up v m layer file q s)
  count : Outside (word v 4+248,8) (hiddenWrites v m pos layer file q s)
  down : DownInput v m hq hs (activatedWrites v m pos layer file q s)
  downProjection : DownProjection v m (downMatrix v m layer file hq hs) (downWrites v m pos layer file q s hq hs)
  counter : CounterInput v m layer (layerWrites v m pos layer file q s hq hs)

theorem Body.after {v a m n pos layer file q s hq hs W} (p : Body v m pos layer file q s hq hs)
    (r : View v a m n) (f : KeptBytes m n W) (lock : Protect v m layer file q s hq hs W) :
    Body a n pos layer file q s hq hs := by
  refine ⟨Incoming.quantizer r f p.quant lock.desc lock.quantGroup,Incoming.projector r f p.projection lock,Incoming.fields r p.fields,Incoming.scale r f p.normalization,
    Incoming.quantFields r p.quantFields,?_,?_,?_,?_,?_,?_⟩
  · rw [r.hidden]; exact Incoming.matrices r f p.matrices lock
  · rw [r.mat,r.mat]; exact Incoming.activation r f p.activation
  · rw [r.sp,r.hidden]; exact p.count
  · rw [r.activated]; exact Incoming.down r f p.down lock
  · rw [r.downWrites]; exact Incoming.downProjection r f p.downProjection lock
  · rw [r.layer]; exact Incoming.counter r f p.counter

theorem Body.layerInput {v m pos layer file q s hq hs} (p : Body v m pos layer file q s hq hs)
    (head : Input img.code π Img.place_expf v m pos) (outer : Outer v m pos) : LayerInput v m pos layer file q s :=
  ⟨head,outer,p.quant,p.projection,p.fields,p.normalization,p.quantFields,p.matrices,p.activation,p.count⟩

end ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
