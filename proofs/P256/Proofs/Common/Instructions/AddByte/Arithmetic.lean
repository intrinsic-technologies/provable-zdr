import X86Proofs.Instructions.Add.Operation

namespace P256.Proofs.Common.Instructions.AddByte

open X86Proofs

theorem add_ff_carry (x : BitVec 8) :
    (addSpec x 0xff).2.CF = decide (x ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [addSpec, decide_eq_true_eq]
  change (x + 255#8).toNat ≠ x.toNat + 255 ↔ x ≠ 0
  rw [BitVec.toNat_add]
  change (x.toNat + 255) % 256 ≠ x.toNat + 255 ↔ x ≠ 0
  have hx := x.isLt
  have hz : x = 0 ↔ x.toNat = 0 := by rw [← BitVec.toNat_inj]; rfl
  simp only [ne_eq, hz]
  omega

end P256.Proofs.Common.Instructions.AddByte
