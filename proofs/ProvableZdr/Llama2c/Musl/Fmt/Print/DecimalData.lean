import ProvableZdr.Llama2c.Musl.Fmt.Print.DigitBytes
import ProvableZdr.Llama2c.Musl.Fmt.Print.Signed

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Stdio.Formats

theorem digitsBound (k n : Nat) (h : n<10^k) : (digits n).length≤k := by
  induction k generalizing n with
  | zero =>
    have nz : n=0 := by simpa only [Nat.pow_zero,Nat.lt_one_iff] using h
    simp [nz,digits]
  | succ k ih =>
    by_cases small : n<10
    · by_cases z : n=0
      · simp [z,digits]
      · simp only [digits,ite_eq_right z,asciiDigit small,List.length_singleton]; omega
    · rw [digitsLarge (by omega),List.length_append,List.length_singleton]
      apply Nat.succ_le_succ
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using h

theorem intDigitsBound (x : BitVec 32) : (digits x.toInt.natAbs).length≤10 :=
  digitsBound 10 _ (by have bound := magnitudeBound x; omega)

/-- The machine's zero-padding and sign chunks plus the real digit span
are exactly the mathematical rendering used by the release interface. -/
theorem intChunks (x : BitVec 32) :
    (if x.toInt<0 then ascii "-" else []) ++
      ((if x.toInt=0 then ascii "0" else []) ++ digits x.toInt.natAbs) = decimal x.toInt := by
  by_cases z : x.toInt=0
  · rw [z]; decide +kernel
  · have nz : x.toInt.natAbs ≠ 0 := by simpa using z
    simp [digits,nz,z,decimal]

/-- The bounded digit bytes reside immediately before the end of the
formatter's 24-byte local buffer. -/
theorem digitData {m B} (fr : Region m B 336) (x : BitVec 32) :
    let bs := digits x.toInt.natAbs
    let p := B+232#64-u64 bs.length
    let after := prependDigits m (B+232#64) bs.reverse
    KeptBytes m after [(p,bs.length)] ∧ DigitBytes after p bs := by
  dsimp only
  let bs := digits x.toInt.natAbs
  have len : bs.length≤10 := intDigitsBound x
  let off := 232-bs.length
  have offSum : off+bs.length=232 := by dsimp [off]; omega
  have addr : B+232#64-u64 bs.length=B+u64 off := by
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,←BitVec.ofNat_add,offSum]
  have finish : B+u64 off+u64 bs.reverse.length=B+232#64 := by
    rw [List.length_reverse,BitVec.add_assoc,←BitVec.ofNat_add,offSum]
  have sub := fr.sub off 11 (by dsimp [off]; omega) (by decide)
  have data := prependBytes bs.reverse sub (by simp; omega)
  rw [finish,List.reverse_reverse,List.length_reverse] at data
  change _ ∧ DigitBytes _ (B+232#64-u64 bs.length) bs
  rwa [addr]

end ProvableZdr.Llama2c.Musl.Fmt.Print
