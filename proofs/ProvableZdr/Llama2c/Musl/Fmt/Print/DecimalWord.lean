import ProvableZdr.Llama2c.Musl.Fmt.Print.DecimalNat
import X86Proofs.Instructions.Mul.Operation

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs

def digit (n : Nat) := UInt8.ofNat (48 + n)
abbrev reciprocal := 0xcccccccccccccccd#64

private theorem highShift (x y : BitVec 64) :
    ((mulResult x y).2 >>> 3).toNat = ((x.toNat*y.toNat % 2^128 / 2^64) % 2^64) / 8 := by
  unfold mulResult
  rw [BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

private theorem reciprocalNat : reciprocal.toNat = 14757395258967641293 := by decide +kernel

/-- At 0x409c07 the high half of the unsigned multiply, shifted by three,
is the quotient by ten for the whole magnitude range of a signed C int. -/
theorem div10 (n : Nat) (fits : n ≤ 2^31) :
    (mulResult (BitVec.ofNat 64 n) reciprocal).2 >>> 3 = BitVec.ofNat 64 (n/10) := by
  apply BitVec.eq_of_toNat_eq
  rw [highShift,reciprocalNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  exact reciprocalQuotient n fits

/-- The scale, subtract and ASCII adjustment following the multiply. -/
theorem rem10 (n : Nat) :
    let q := BitVec.ofNat 64 (n/10)
    (((BitVec.ofNat 64 n - ((q + (q <<< 2)) + (q + (q <<< 2)))).setWidth 32) + 48#32).setWidth 8 =
      (digit (n%10)).toBitVec := by
  dsimp only
  have sh : BitVec.ofNat 64 (n/10) <<< 2 = BitVec.ofNat 64 ((n/10)*4) := by
    rw [BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  rw [sh]
  have rem : BitVec.ofNat 64 n -
      ((BitVec.ofNat 64 (n/10) + BitVec.ofNat 64 ((n/10)*4)) +
       (BitVec.ofNat 64 (n/10) + BitVec.ofNat 64 ((n/10)*4))) = BitVec.ofNat 64 (n%10) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have sum : n / 10 + n / 10 * 4 + (n / 10 + n / 10 * 4) + n%10 = n := by omega
    exact BitVec.sub_eq_iff_eq_add.mpr (by rw [← BitVec.ofNat_add]; congr 1; omega)
  rw [rem]
  change _ = BitVec.ofNat 8 (48 + (n%10))
  rw [Nat.add_comm 48]
  simp [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le]

end ProvableZdr.Llama2c.Musl.Fmt.Print
