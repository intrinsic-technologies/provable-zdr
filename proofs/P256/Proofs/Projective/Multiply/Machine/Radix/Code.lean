import P256.Proofs.Projective.Multiply.Machine.Radix.Initialize
import P256.Proofs.Projective.Multiply.Machine.Radix.Nibbles.Pair
import P256.Proofs.Projective.Multiply.Machine.Radix.Nibbles.Special
import P256.Proofs.Projective.Multiply.Machine.Radix.Nibbles.Finish
import P256.Proofs.Projective.Multiply.Machine.Radix.Recenter.Tail

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Radix

open P256.Spec.Program

theorem initializeBytes_code :
    Extracted.textBytes.toListFrom 0xb728 82 = initializeBytes := by decide +kernel

end P256.Proofs.Projective.Multiply.Machine.Radix
