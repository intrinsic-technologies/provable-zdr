import ProvableZdr.Llama2c.Compute.Forward.QKV.Preserve
import ProvableZdr.Llama2c.Compute.Forward.QKV.Install

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Projection (Outside)
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

/-- Layout at the beginning of the layer reduction. The quantizer later
    supplies the fresh width at RSP+8. -/
structure Before (v : Regs) (m : KernelData) (layer pos : Nat) (file q scale : BitVec 64) : Prop where
  query : QueryInput v m layer file q scale
  key : Operand .key v m layer file q scale (queryWrites v m layer file q scale)
  value : Operand .value v m layer file q scale (throughKey v m layer file q scale)
  keepPtr : Outside (word v 4+112,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes)
  keepOffset : Outside (word v 4+208,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes)
  keepWidth : Outside (word v 4+8,4) (writes v m layer file q scale)
  rotation : RotationInput v m pos (writes v m layer file q scale)

structure Across (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) (W : List Range) : Prop where
  protect : Protect v m layer file q scale W
  position : Outside (word v 4+76,4) W
  rom : Outside (0x413000,8192) W
  cache : Cache.Stable (cacheArgs v m) m W

theorem buffers_after {v a m n layer file q scale W} (p : QueryInput v m layer file q scale)
    (lock : Protect v m layer file q scale W) (f : KeptBytes m n W) (r : Addresses v a m n layer file q scale) :
    buffers a n=buffers v m := by
  have field (i : Nat) (fit : Fits i 8 232) := lock.fields.field f p.kernel.injective p.model (bits:=64) fit
  have query : memLoad n (model v m+208) 64=memLoad m (model v m+208) 64 := field 208 ⟨by decide,by decide⟩
  have key : memLoad n (model v m+216) 64=memLoad m (model v m+216) 64 := field 216 ⟨by decide,by decide⟩
  unfold buffers; rw [r.sp,r.model,query,key]

/-- Recover all QKV and rotation hypotheses at the returned quantizer state.
    The saved width, RSP, descriptor and dimension come from that return. -/
theorem resume {v a m n layer pos file q scale W} (p : Before v m layer pos file q scale)
    (lock : Across v m layer file q scale W) (f : KeptBytes m n W)
    (sp : word a 4=word v 4) (desc : word a 5=word v 5) (dim : word a 12=4096)
    (width : memLoad n (word v 4+8) 32=128) (ctrl : Rope.Powf.DefaultControl a) :
    Input a n layer pos file q scale ∧ Addresses v a m n layer file q scale := by
  obtain ⟨query,r⟩ := preserveQuery p.query lock.protect f sp desc dim
  have buf := buffers_after p.query lock.protect f r
  have rot := p.rotation
  have prior : RotationInput v m pos W := ⟨rot.entry,rot.posLt,lock.position,lock.protect.width,lock.rom,rot.descriptor,rot.offset⟩
  refine ⟨⟨query,?_,?_,?_,?_,sp.symm ▸ width,?_,?_,ctrl⟩,r⟩
  · rw [r.queryWrites]; exact preserveOperand .key p.key lock.protect f r
  · rw [r.throughKey]; exact preserveOperand .value p.value lock.protect f r
  · rw [sp,r.matrix,r.matrix]; exact p.keepPtr
  · rw [sp,r.matrix,r.matrix]; exact p.keepOffset
  · rw [sp,r.writes]; exact p.keepWidth
  · rw [r.writes]
    exact ⟨buf.symm ▸ prior.after f,rot.posLt,sp.symm ▸ rot.keepPosition,sp.symm ▸ rot.keepWidth,rot.keepROM,
      by rw [sp,buf]; exact rot.descriptor,by rw [sp,buf]; exact rot.offset⟩

end ProvableZdr.Llama2c.Compute.Forward.QKV
