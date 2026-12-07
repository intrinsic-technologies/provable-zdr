import ProvableZdr.Llama2c.Compute.Forward.Rope.Exponents

namespace ProvableZdr.Llama2c.Compute.Forward.Rope
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

/-- Binary32 representation of the nonnegative integer position, exact through 511. -/
def positionBits (p : Nat) : BitVec 32 :=
  if p = 0 then 0 else
    let e := Nat.log2 p
    BitVec.ofNat 32 ((127+e)*2^23 + (p*2^23/2^e-2^23))

private def converted (p : Nat) : BitVec 32 :=
  movsStoreSpec 32 (cvtsi2sSpec 32 32 0x1f80 0 (BitVec.ofNat 32 p))

private theorem table : (List.range 512).all (fun p => converted p == positionBits p) = true := by decide +kernel

theorem positionAt {mx : BitVec 32} (controls : mxcsrControlBits mx = mxcsrControlBits 0x1f80)
    {p : Nat} (bound : p < 512) : movsStoreSpec 32 (cvtsi2sSpec 32 32 mx 0 (BitVec.ofNat 32 p)) = positionBits p := by
  unfold cvtsi2sSpec
  rw [intControl controls]
  exact beq_iff_eq.mp (List.all_eq_true.mp table p (List.mem_range.mpr bound))

end ProvableZdr.Llama2c.Compute.Forward.Rope
