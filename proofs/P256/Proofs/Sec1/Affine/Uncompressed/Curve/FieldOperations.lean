import P256.Spec.Operations

namespace P256.Proofs.Sec1.Affine.Uncompressed.Curve

abbrev multiplyMod (x y : Nat) := x*y%P256.Spec.Operations.domain.p
abbrev addMod (x y : Nat) := (x+y)%P256.Spec.Operations.domain.p

end P256.Proofs.Sec1.Affine.Uncompressed.Curve
