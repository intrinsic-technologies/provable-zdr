import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Coverage
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Frozen

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 16000

private theorem divide {mx : BitVec 32} (h : Powf.Default mx) (a : BitVec 128) (b : BitVec 32) :
    divsSpec 32 mx a b = divsSpec 32 0x1f80 a b := by unfold divsSpec; rw [arithControl h]
private theorem multiply {mx : BitVec 32} (h : Powf.Default mx) (a : BitVec 128) (b : BitVec 32) :
    mulsSpec 32 mx a b = mulsSpec 32 0x1f80 a b := by unfold mulsSpec; rw [arithControl h]

theorem short {mx : BitVec 32} (ctrl : Powf.Default mx) {j p : Nat} (hj : j < 64) (hp : p < 512) :
    (movdSpec 32 32 (angle mx (Powf.value j) (positionBits p)) &&& 0x7fffffff).toNat ≤ 0x4dc90fda := by
  unfold angle
  dsimp only
  rw [multiply ((mxcsrControlBits_mxOr ..).trans ctrl),divide ctrl]
  change (movdSpec 32 32 (mulsSpec 32 0x1f80 (Powf.Table.divide (Powf.value j)) (positionBits p)) &&& 0x7fffffff).toNat ≤ _
  rw [Powf.reciprocalAt hj]
  exact coverage hp hj

private theorem lowLane (x : BitVec 128) : x.setWidth 32 = movdSpec 32 32 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [movdSpec,hi,show i < 128 by omega]

/-- At the hardware call in block 34, a rotary powf return and the stored position
discharge the actual sincosf range guard, independently of exception status bits. -/
theorem shortCall {img : Image KernelData} {π : Placement} {m : KernelData}
    (lookup : img.func "forward" = some (ir π)) (v : Regs) {j p : Nat} (hj : j < 64) (hp : p < 512)
    (ctrl : Powf.DefaultControl v) (power : movdSpec 32 32 (Value.get 128 v[23]) = Powf.value j)
    (one : Readable m (word v 4+32) 4) (loadOne : memLoad m (word v 4+32) 32 = 0x3f800000)
    (position : Readable m (word v 4+24) 4) (stored : memLoad m (word v 4+24) 32 = positionBits p)
    (pushRet : Writable img.code m (word v 4-8) 8) :
    ∃ args, (block 34 (b34 π) v m).blockStep img =
      .ofOption (Thread.enterFn img "sincosf" args (memStore m (word v 4-8) (π.pc code 286))
        [.call "forward" 35 (some ⟨64,π.pc code 286⟩)]) ∧ Musl.Libm.RemPio2f.small args ∧
      word args 7 = word v 4+300 ∧ word args 6 = word v 15 ∧ word args 4 = word v 4-8 ∧ savedControls args = savedControls v := by
  obtain ⟨args,step,lane,rest⟩ := sincosCall lookup v (maskedControl ctrl) one loadOne position pushRet
  refine ⟨args,step,?_,rest⟩
  unfold Musl.Libm.RemPio2f.small
  rw [lane,lowLane,power,stored]
  exact short ctrl hj hp

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
