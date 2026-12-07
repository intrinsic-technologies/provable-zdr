import ProvableZdr.Basic

namespace ProvableZdr.Llama2c

/-- A range of bytes: its start address and length. -/
abbrev Range := BitVec 64 × Nat

/-- Two ranges are numerically disjoint (and each fits below `userLimit`). -/
def NumDisjoint (r₁ r₂ : Range) : Prop :=
  r₁.1.toNat + r₁.2 ≤ r₂.1.toNat ∨ r₂.1.toNat + r₂.2 ≤ r₁.1.toNat

theorem NumDisjoint.symm {r₁ r₂ : Range} (h : NumDisjoint r₁ r₂) : NumDisjoint r₂ r₁ :=
  h.elim Or.inr Or.inl

end ProvableZdr.Llama2c
