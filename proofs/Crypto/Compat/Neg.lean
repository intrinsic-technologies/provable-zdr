import X86Proofs.Instructions.Neg.Operation
import X86Proofs.Instructions.Sub.Operation

set_option autoImplicit false
open X86Proofs

namespace Crypto.Compat
open X86 X86.Machine X86.UserProcess X86.Helpers
/-- The arithmetic flags of NEG agree with subtracting its operand from zero. -/
theorem neg_flags {n : Nat} (x : BitVec n) : (negSpec x).2 = (subSpec 0 x).2 := by
  have positive {width : Nat} (y : BitVec width) : (0 < y.toNat) ↔ y ≠ 0 := by
    rw [Nat.pos_iff_ne_zero]
    change (y.toNat ≠ (0 : BitVec width).toNat) ↔ y ≠ 0
    exact not_congr BitVec.toNat_inj
  have lowPositive : (0 < x.toNat % 16) ↔ x.extractLsb' 0 4 ≠ 0 := by
    simpa [BitVec.extractLsb'_toNat] using positive (x.extractLsb' 0 4)
  simp [negSpec, subSpec, positive, lowPositive]

theorem neg_operation {σ : Type} {n : Nat} (hsize : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (s : X86.State σ) (x : BitVec n) :
    (X86.Instructions.Operations.NEG n x).run s =
      (.ok (-x), setFlags s (subSpec 0 x).2) := by
  rw [X86Proofs.neg_operation s n hsize x]
  rw [← neg_flags x]
  rfl

end Crypto.Compat
