import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

private theorem extract_before (a b : ByteArray) {i j} (bound : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le bound,
    show b.extract (i-a.size) 0 = .empty from ByteArray.extract_eq_empty_iff.mpr (by simp), ByteArray.append_empty]

private theorem parse_prefix (a b : ByteArray) (fuel extra start : Nat) :
    records.go a fuel start <+: records.go (a ++ b) (fuel + extra) start := by
  induction fuel generalizing start with
  | zero => simp [records.go]
  | succ fuel ih =>
    rw [Nat.succ_add]
    conv => lhs; rw [records.go]
    conv => rhs; rw [records.go]
    by_cases header : start + 8 ≤ a.size
    · have h3 : start + 3 ≤ a.size := by omega
      have magic := extract_before a b (i := start) h3
      have len := extract_before a b (i := start+4) header
      by_cases matchMagic : a.extract start (start+3) = "ZG1".toUTF8
      · let n := Hpke.fromBE (a.extract (start+4) (start+8))
        by_cases full : start + 8 + n ≤ a.size
        · have byte : (a ++ b)[start+3]! = a[start+3]! := by
            have lt : start+3 < a.size := by omega
            rw [getElem!_pos (a ++ b) _ (by simp; omega), ByteArray.getElem_append_left lt, getElem!_pos a _ lt]
          have fit : start+8+n ≤ a.size+b.size := by omega
          have h8 : start+8 ≤ a.size+b.size := by omega
          simp [-String.toUTF8_eq_toByteArray, magic, len, matchMagic, Nat.not_lt.mpr header,
            Nat.not_lt.mpr h8, show Hpke.fromBE (a.extract (start+4) (start+8)) = n from rfl,
            Nat.not_lt.mpr full, Nat.not_lt.mpr fit, byte, extract_before a b full, ih]
        · have incomplete : a.size < start+8+n := by omega
          simp [-String.toUTF8_eq_toByteArray, matchMagic, show Hpke.fromBE (a.extract (start+4) (start+8)) = n from rfl, incomplete]
      · simp [-String.toUTF8_eq_toByteArray, matchMagic]
    · simp [Nat.lt_of_not_ge header]

/-- Appending bytes can complete an earlier partial header or payload but
preserves every record already observed, including on malformed input. -/
theorem records_prefix (a b : ByteArray) : records a <+: records (a ++ b) := by
  have enough : a.size / 8 ≤ (a ++ b).size / 8 := by rw [ByteArray.size_append]; omega
  simpa only [records, Nat.add_sub_of_le enough] using
    parse_prefix a b (a.size / 8) ((a ++ b).size / 8 - a.size / 8) 0

end ProvableZdr.Gate.Contracts.Wire
