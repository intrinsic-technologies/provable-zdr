import X86Proofs.Instructions.Imul.Operation
import P256.Proofs.Common.Instructions.Imul.Spec

set_option autoImplicit false

open X86Proofs

namespace P256.Proofs.Common.Instructions

open X86 X86.Helpers

theorem imul64_operation {σ : Type} (s : X86.State σ) (a b : BitVec 64) :
    (X86.Instructions.Operations.IMUL_SINGLE 64 a b).run s =
      (.ok (a * b), setFlags {s with oracle := oracleSkip s.oracle 4}
        (imulSpec64 s.oracle a b).2) := by
  refine (X86Proofs.imul_operation s 64 (by decide) a b).trans ?_
  have flag (x y : Int) : (x != y) = decide (x ≠ y) := by
    by_cases h : x = y <;> simp [h]
  simp [flag, X86Proofs.imulSpec, imulSpec64, imulOverflow64, BitVec.ofInt_mul,
    oracleSkip]

end P256.Proofs.Common.Instructions
