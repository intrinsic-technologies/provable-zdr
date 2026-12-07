import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import P256.Proofs.Field.Interface

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto X86 X86.Machine X86.UserProcess X86Proofs
open Prelude P256.Proofs.Program
open P256.Proofs.Field
attribute [local instance] bodyBindings

abbrev FieldEqualityRows : Prop :=
  ∀ x y : Nat, NestedRows 0x1143f0 32 32
    (fun s => [registerRegion s .rsi 32,registerRegion s .rdi 32])
    (fun s b => CalleePre s b 0x1143f0 32 32 32 ∧
      MontgomeryAt s (s.regValue .rsi) x ∧ MontgomeryAt s (s.regValue .rdi) y)
    (fun _ t => (t.regValue .rax).setWidth 8 = if y=x then 1 else 0)

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
