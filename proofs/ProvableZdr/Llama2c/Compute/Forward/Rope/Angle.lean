import ProvableZdr.Llama2c.Musl.Libm.Sincosf
import ProvableZdr.Llama2c.Img.Evals56

namespace ProvableZdr.Llama2c.Compute.Forward.Rope
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 16000

/-- Binary32 reciprocal and product in block 34, including the status flags from DIVSS. -/
def angle (mx pow position : BitVec 32) : BitVec 128 :=
  let one := movsLoadSpec 32 (0x3f800000 : BitVec 32)
  let reciprocal := divsSpec 32 mx one pow
  mulsSpec 32 (mxOr mx (divsFlags 32 mx one pow)) reciprocal position

/-- With the default MXCSR, position 1 and a hypothetical powf return of 2^-30
produce 2^30, outside the proved short-reduction interval. -/
theorem opaqueCounterexample :
    movdSpec 32 32 (angle 0x1f80 0x30800000 0x3f800000) = 0x4e800000 ∧
      0x4dc90fda < (movdSpec 32 32 (angle 0x1f80 0x30800000 0x3f800000)).toNat := by decide +kernel

def block (label : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"forward",label,0,⟨v,body,m⟩,[]⟩

variable {img : Image KernelData} {π : Placement} {m : KernelData}
variable (lookup : img.func "forward" = some (ir π))
include lookup

/-- The actual sincosf call site exposes exactly the preceding angle expression. The two
output pointers, the hardware return and the MXCSR control bits are carried to the callee. -/
theorem sincosCall (v : Regs) (mx : MxcsrMasked v)
    (one : Readable m (word v 4+32) 4) (loadOne : memLoad m (word v 4+32) 32 = 0x3f800000)
    (position : Readable m (word v 4+24) 4) (pushRet : Writable img.code m (word v 4-8) 8) :
    ∃ args, (block 34 (b34 π) v m).blockStep img =
      .ofOption (Thread.enterFn img "sincosf" args (memStore m (word v 4-8) (π.pc code 286))
        [.call "forward" 35 (some ⟨64,π.pc code 286⟩)]) ∧
      Value.get 128 args[23] = angle (Value.get 32 v[39]) ((Value.get 128 v[23]).setWidth 32)
        (memLoad m (word v 4+24) 32) ∧ word args 7 = word v 4+300 ∧ word args 6 = word v 15 ∧
      word args 4 = word v 4-8 ∧ savedControls args = savedControls v := by
  change Readable m (Value.get 64 v[4]+32) 4 at one
  change memLoad m (Value.get 64 v[4]+32) 32 = _ at loadOne
  change Readable m (Value.get 64 v[4]+24) 4 at position
  change Writable img.code m (Value.get 64 v[4]-8) 8 at pushRet
  have mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  unfold block
  rw [Thread.blockStep_enter lookup,b34_eval]
  dsimp only
  simp only [one,loadOne,position,pushRet,mask,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  exact ⟨rfl,rfl,rfl,rfl,savedControls_mxOr2 rfl rfl⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope
