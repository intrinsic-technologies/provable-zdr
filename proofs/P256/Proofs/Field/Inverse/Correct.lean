import P256.Proofs.Field.Inverse.OfCore
import P256.Proofs.Field.Inverse.SafeGcd.Core

set_option autoImplicit false

namespace P256.Proofs.Field.Inverse

open P256.Spec.Operations P256.Proofs.Program
open Standards.SECG.ECC X86.Machine X86.UserProcess

theorem inverse_correct [Bindings] {s : RamState} {boundary : ReturnBoundary} {z : Nat}
    (pre : Pre s boundary) (input : MontgomeryAt s (s.regValue .rsi) z) :
    ∃ t, CalleeResult s t boundary 40 880 ∧
      MontgomeryAt t (s.regValue .rdi) (Curve.inverse domain.p z) ∧
      t.external[s.regValue .rdi + 32]? = some (if z = 0 then 0 else 1) :=
  inverse_correct_of_core SafeGcd.Core.nonzero_correct SafeGcd.Core.zero_correct pre input

end P256.Proofs.Field.Inverse
