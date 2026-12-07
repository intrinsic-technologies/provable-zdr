import Init.Omega
namespace ProvableZdr.Llama2c.Musl.Fmt.Print

theorem reciprocalQuotient (n : Nat) (fits : n ≤ 2^31) :
    (((n % 2^64 * 14757395258967641293) % 2^128 / 2^64) % 2^64) / 8 = (n/10) % 2^64 := by
  have hn : n < 2^64 := Nat.lt_of_le_of_lt fits (by decide)
  have hp : n * 14757395258967641293 < 2^128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ fits) (by decide)
  have hh : n * 14757395258967641293 / 2^64 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 hp
  have hq : n/10 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self n 10) hn
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hq,
      Nat.div_div_eq_div_mul]
  let q := n/10
  let r := n%10
  let M := 14757395258967641293
  let D := 2^64 * 8
  have qr : q*10+r = n := Nat.div_add_mod' n 10
  have factor : 10*M = D+2 := by decide
  have splitProd : n*M = q*D + (q*2 + r*M) := by
    calc n*M = (q*10+r)*M := congrArg (· * M) qr.symm
         _ = q*D + (q*2 + r*M) := by rw [Nat.add_mul, Nat.mul_assoc, factor, Nat.mul_add, Nat.add_assoc]
  have endDigit : r ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt n (by decide))
  have quotient : q ≤ 2^31 := Nat.le_trans (Nat.div_le_self n 10) fits
  have tiny : q*2+r*M < D := Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul_right 2 quotient) (Nat.mul_le_mul_right M endDigit)) (by decide)
  change n*M/D = q
  apply Nat.div_eq_of_lt_le
  · rw [splitProd]; exact Nat.le_add_right _ _
  · rw [splitProd, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left tiny _

end ProvableZdr.Llama2c.Musl.Fmt.Print
