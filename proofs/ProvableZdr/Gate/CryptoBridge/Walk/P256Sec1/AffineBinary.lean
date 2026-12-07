import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import P256.Proofs.Field.Interface

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto X86 X86.Machine X86.UserProcess X86Proofs
open Prelude P256.Proofs.Program
open P256.Proofs.Field
attribute [local instance] bodyBindings

/-- The binary field routines consume Montgomery values at RSI and RDX.
Field selection additionally constrains the control word in RCX. -/
abbrev BinaryFieldRows (entry : BitVec 64) (reserve : Nat) (control : BitVec 64 → Prop) (op : Nat → Nat → Nat) : Prop :=
  ∀ x y, NestedRows entry 32 reserve (fun s => [registerRegion s .rsi 32,registerRegion s .rdx 32])
    (fun s b => BinaryFieldPre s b entry reserve ∧ control (s.regValue .rcx) ∧
      MontgomeryAt s (s.regValue .rsi) x ∧ MontgomeryAt s (s.regValue .rdx) y)
    (fun s t => MontgomeryAt t (s.regValue .rdi) (op x y))

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
