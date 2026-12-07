import P256.Proofs.Sec1.EncodedPoint
import P256.Proofs.Projective.Representation
import P256.Proofs.Program.ScalarFrame.State

set_option autoImplicit false

namespace P256.Proofs.ProjectiveWrapper.Decode

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs Standards.SECG.ECC

def projective (point : Curve.Point) : Projective :=
  match point with
  | .infinity => ⟨0, 1, 0⟩
  | .affine x y => ⟨x, y, 1⟩

end P256.Proofs.ProjectiveWrapper.Decode
