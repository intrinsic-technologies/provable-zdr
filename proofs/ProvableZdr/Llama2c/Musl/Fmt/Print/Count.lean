import ProvableZdr.Llama2c.Musl.Fmt.Print.Walk

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs

abbrev intMax := 2147483647
abbrev u32 (n : Nat) := BitVec.ofNat 32 n
abbrev u64 (n : Nat) := BitVec.ofNat 64 n

theorem narrowCount (n : Nat) : (u64 n).setWidth 32 = u32 n :=
  BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64) n

theorem widenCount {n : Nat} (fits : n ≤ intMax) : (u32 n).setWidth 64 = u64 n :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by change n ≤ 2147483647 at fits; omega)

theorem signed32 {n : Nat} (fits : n ≤ intMax) : (u32 n).toInt = Int.ofNat n := by
  have nat : (u32 n).toNat = n := Nat.mod_eq_of_lt (by change n ≤ 2147483647 at fits; omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [nat]; change n ≤ 2147483647 at fits; omega), nat]; rfl

theorem signed64 {n : Nat} (fits : n ≤ intMax) : (u64 n).toInt = Int.ofNat n := by
  have nat : (u64 n).toNat = n := Nat.mod_eq_of_lt (by change n ≤ 2147483647 at fits; omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [nat]; change n ≤ 2147483647 at fits; omega), nat]; rfl

theorem extendCount {n : Nat} (fits : n ≤ intMax) : (u32 n).signExtend 64 = u64 n := by
  unfold BitVec.signExtend
  rw [signed32 fits]; rfl

theorem countRoom {n : Nat} (fits : n ≤ intMax) : 0x7fffffff#32 - u32 n = u32 (intMax-n) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.ofNat_add, Nat.sub_add_cancel fits]

end ProvableZdr.Llama2c.Musl.Fmt.Print
