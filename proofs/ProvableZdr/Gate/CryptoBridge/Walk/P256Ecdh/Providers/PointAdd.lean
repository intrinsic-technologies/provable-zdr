import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import P256.Proofs.Projective.Formula

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Prelude X86 X86.Machine X86.UserProcess X86Proofs P256.Proofs P256.Proofs.Program
attribute [local instance] bodyBindings

/-- In-place projective addition reads both the destination and the independent source. -/
abbrev EcdhPointAddRows : Prop :=
  ∀ left right : P256.Proofs.Projective,
    NestedRows 0x1051f0 96 920 (fun s => [registerRegion s .rdi 96,registerRegion s .rsi 96])
      (fun s b => CalleePre s b 0x1051f0 96 96 920 ∧ ProjectiveAt s (s.regValue .rdi) left ∧
        ProjectiveAt s (s.regValue .rsi) right)
      (fun s t => ProjectiveAt t (s.regValue .rdi) (left.add right))

end ProvableZdr.Gate.CryptoBridge.P256Body
