import X86Proofs.Instructions.Mul.Operation
import P256.Proofs.Common.Instructions.Mul.Spec

set_option autoImplicit false

open X86Proofs

namespace P256.Proofs.Common.Instructions

open X86 X86.Helpers

theorem mul64_operation {σ : Type} [X86.Machine.PhysicalMemory σ] (s : X86.State σ) (src : BitVec 64) :
    (X86.Instructions.Operations.MUL 64 src).run s = (.ok (), mulResult64 s src) := by
  have high (a b : BitVec 64) : (X86Proofs.mulResult a b).2 = mulHigh64 a b := by
    exact (X86Proofs.ofInt_natMul_hi 64 a.toNat b.toNat).symm.trans
      (mulHigh64_eq_ofInt a b).symm
  refine (X86Proofs.mul_operation s 64 (by decide) src).trans ?_
  simp [X86Proofs.mulSpec, X86Proofs.mulResult_fst, high, mulResult64, mulStatus64,
    Operand.read, Operand.write, mergeGPR_64, oracleSkip, setFlags, gprIndex]

end P256.Proofs.Common.Instructions
