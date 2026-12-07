import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import P256.Proofs.Sec1.Decompress.Convert.Interface
import P256.Proofs.SecretKeyFromBytes.Scalar.Representation

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto X86 X86.Machine X86.UserProcess X86Proofs
open Prelude P256.Proofs.Program
open P256.Spec P256.Proofs.Sec1 P256.Proofs.Field P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- Both coordinates call the field multiplier with the linked radix squared
as its right operand and the linked P-256 modulus. -/
abbrev CoordinateMontgomeryRows : Prop :=
  ∀ x : Nat, NestedRows 0x108f70 32 160
    (fun s => [registerRegion s .rsi 32, registerRegion s .rdx 32, registerRegion s .rcx 32])
    (fun s b => Decompress.Convert.Pre s b ∧ Nat256At s (s.regValue .rsi) x)
    (fun s t => MontgomeryAt t (s.regValue .rdi) (x % Operations.domain.p))

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
