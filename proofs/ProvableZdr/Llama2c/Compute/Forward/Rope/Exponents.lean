import ProvableZdr.Llama2c.Compute.Forward.Rope.Power
import ProvableZdr.Llama2c.Compute.Forward.Rope.Controls
import ProvableZdr.Llama2c.Img.Image
import ProvableZdr.Llama2c.Basic.Release

namespace ProvableZdr.Llama2c.Compute.Forward.Rope
open X86 X86.Machine X86.Helpers X86Proofs X86Proofs.Lift X86Proofs.VM
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Binary32 encoding of j/64 for 0 ≤ j < 64. Nonzero values are normal and exact. -/
def exponentBits (j : Nat) : BitVec 32 :=
  if j = 0 then 0 else
    let e := Nat.log2 j
    BitVec.ofNat 32 ((121+e)*2^23 + (j*2^23/2^e-2^23))

private theorem table :
    (List.range 64).all (fun j => exponent 0x1f80 j == movsLoadSpec 32 (exponentBits j)) = true := by decide +kernel

/-- The staleness of exception status bits between consecutive lanes does not affect the exponent. -/
theorem packedExponentAt {mx : BitVec 32} (controls : mxcsrControlBits mx = mxcsrControlBits 0x1f80)
    {j : Nat} (h : j < 64) : exponent mx j = movsLoadSpec 32 (exponentBits j) := by
  have same : exponent mx j = exponent 0x1f80 j := by
    unfold exponent cvtsi2sSpec cvtsi2sFlags divsSpec
    dsimp only
    rw [intControl controls]
    have update (f : BitVec 6) : mxcsrControlBits (mxOr mx f) = mxcsrControlBits (mxOr 0x1f80 f) := by
      rw [mxcsrControlBits_mxOr,mxcsrControlBits_mxOr,controls]
    rw [arithControl (update _)]
  rw [same]
  exact beq_iff_eq.mp (List.all_eq_true.mp table j (List.mem_range.mpr h))

theorem exponentAt {mx : BitVec 32} (controls : mxcsrControlBits mx = mxcsrControlBits 0x1f80)
    {j : Nat} (h : j < 64) : movdSpec 32 32 (exponent mx j) = exponentBits j := by
  rw [packedExponentAt controls h]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp [movdSpec,movsLoadSpec,bound,show i < 128 by omega]

theorem frozenBase : baseAddress Img.place_forward = (0x413748 : BitVec 64) ∧
    elfBytes.readLE 0x13748 4 = 0x461c4000 := by constructor <;> decide +kernel

end ProvableZdr.Llama2c.Compute.Forward.Rope
