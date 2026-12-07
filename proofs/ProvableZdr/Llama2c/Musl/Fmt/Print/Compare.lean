import ProvableZdr.Llama2c.Musl.Fmt.Print.Count

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs

theorem countEq {a b : Nat} (fa : a≤intMax) (fb : b≤intMax) : (u32 a == u32 b) = decide (a=b) := by
  by_cases eq : a=b
  · simp [eq]
  · have ne : u32 a ≠ u32 b := by
      intro h; have nat := congrArg BitVec.toNat h
      change a%2^32 = b%2^32 at nat
      change a≤2147483647 at fa; change b≤2147483647 at fb
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at nat
      exact eq nat
    simp [ne,eq]

theorem countLT {a b : Nat} (fa : a≤intMax) (fb : b≤intMax) :
    decide ((u32 a).toInt < (u32 b).toInt) = decide (a<b) := by
  rw [signed32 fa,signed32 fb]
  change decide ((a : Int) < (b : Int)) = _
  simp

theorem countLE {a b : Nat} (fa : a≤intMax) (fb : b≤intMax) :
    ((u32 a == u32 b) || decide ((u32 a).toInt < (u32 b).toInt)) = decide (a≤b) := by
  rw [countEq fa fb,countLT fa fb]
  by_cases eq : a=b <;> by_cases lt : a<b <;> simp_all <;> omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
