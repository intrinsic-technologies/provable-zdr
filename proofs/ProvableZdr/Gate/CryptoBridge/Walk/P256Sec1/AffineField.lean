import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinary

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto X86 X86.Machine X86.UserProcess X86Proofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

abbrev FieldSelectRows : Prop :=
  ∀ take : Bool, BinaryFieldRows 0x114380 128 (fun rcx => rcx.setWidth 8 = if take then 1 else 0)
    (fun left right => if take then right else left)

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
