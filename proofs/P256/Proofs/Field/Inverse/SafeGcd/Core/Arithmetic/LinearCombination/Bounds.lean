import Std.Tactic

set_option autoImplicit false

namespace P256.Proofs.Field.Inverse.SafeGcd


theorem signed64_natAbs_le (x : BitVec 64) : x.toInt.natAbs ≤ 2^63 := by
  have hlo := BitVec.le_toInt x
  have hhi := BitVec.toInt_lt (x := x)
  rcases Int.natAbs_eq x.toInt with h | h <;> omega

end P256.Proofs.Field.Inverse.SafeGcd
