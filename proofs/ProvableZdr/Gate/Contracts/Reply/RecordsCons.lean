import ProvableZdr.Spec.Gate.Trace

/-! The statement's record parser on a stream that starts with one complete,
well-formed record: that record, then the parse of the remaining bytes. The
session's `drain` consumes its pending buffer in exactly these steps. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate

private theorem go_zero_of_short (b : ByteArray) (fuel pos : Nat) (short : b.size < pos + 8) :
    records.go b fuel pos = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [records.go, short]

/-- Each parsed record consumes at least eight bytes, so fuel beyond the
remaining size over eight leaves the parse unchanged. -/
theorem records_go_fuel (b : ByteArray) :
    ∀ (f g pos : Nat), (b.size - pos) / 8 ≤ f → (b.size - pos) / 8 ≤ g →
      records.go b f pos = records.go b g pos := by
  intro f
  induction f with
  | zero =>
    intro g pos hf _
    have short : b.size < pos + 8 := by omega
    rw [go_zero_of_short b 0 pos short, go_zero_of_short b g pos short]
  | succ f ih =>
    intro g pos hf hg
    by_cases short : b.size < pos + 8
    · rw [go_zero_of_short b _ pos short, go_zero_of_short b g pos short]
    · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [records.go, Id.run]
      split
      · rfl
      · split
        · rfl
        · rename_i _ fits
          exact congrArg (List.cons _) (ih g (pos + 8 + Hpke.fromBE (b.extract (pos + 4) (pos + 8))) (by omega) (by omega))

private theorem extract_shift (b : ByteArray) (p k l : Nat) (hp : p ≤ b.size) :
    (b.extract p b.size).extract k l = b.extract (p + k) (min (p + l) b.size) :=
  ByteArray.extract_extract

/-- Parsing from offset `p + k` reads the same bytes as parsing the suffix
from offset `k`. -/
theorem records_go_shift (b : ByteArray) (p : Nat) (hp : p ≤ b.size) :
    ∀ fuel k, records.go b fuel (p + k) = records.go (b.extract p b.size) fuel k := by
  have size : (b.extract p b.size).size = b.size - p := by
    rw [ByteArray.size_extract]; omega
  intro fuel
  induction fuel with
  | zero => intro k; rfl
  | succ fuel ih =>
    intro k
    simp only [records.go, Id.run]
    by_cases short : p + k + 8 > b.size
    · have short' : k + 8 > (b.extract p b.size).size := by omega
      simp [short, short']
      all_goals (intros; omega)
    · have long : ¬ k + 8 > (b.extract p b.size).size := by omega
      have magic : (b.extract p b.size).extract k (k+3) = b.extract (p+k) (p+k+3) := by
        rw [extract_shift b p k (k+3) hp]; congr 1 <;> omega
      have len : (b.extract p b.size).extract (k+4) (k+8) = b.extract (p+k+4) (p+k+8) := by
        rw [extract_shift b p (k+4) (k+8) hp]; congr 1 <;> omega
      simp only [short, long, magic, len, ite_false]
      split
      · rfl
      · generalize Hpke.fromBE (b.extract (p+k+4) (p+k+8)) = n
        by_cases over : p + k + 8 + n > b.size
        · have over' : k + 8 + n > (b.extract p b.size).size := by omega
          simp [over, over']
          all_goals omega
        · have fit : ¬ k + 8 + n > (b.extract p b.size).size := by omega
          have body : (b.extract p b.size).extract (k+8) (k+8+n) = b.extract (p+k+8) (p+k+8+n) := by
            rw [extract_shift b p (k+8) (k+8+n) hp]; congr 1 <;> omega
          have byte : (b.extract p b.size)[k+3]! = b[p+k+3]! := by
            have lt : k + 3 < (b.extract p b.size).size := by omega
            rw [getElem!_pos (b.extract p b.size) (k+3) lt, ByteArray.getElem_extract, getElem!_pos b (p+k+3) (by omega)]
            simp only [Nat.add_assoc]
          simp only [over, fit, ite_false, body, byte]
          congr 1
          rw [show p + k + 8 + n = p + (k + 8 + n) by omega]
          exact congrArg _ (ih (k + 8 + n))

private theorem extract_clamp (b : ByteArray) (i j : Nat) (h : b.size ≤ j) :
    b.extract i j = b.extract i b.size := by
  have e := @ByteArray.extract_extract b 0 b.size i j
  rw [ByteArray.extract_zero_size] at e
  rw [e]; congr 1 <;> omega

private theorem extract_before (a b : ByteArray) {i j} (bound : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le bound,
    show b.extract (i-a.size) 0 = .empty from ByteArray.extract_eq_empty_iff.mpr (by simp),
    ByteArray.append_empty]

/-- A complete well-formed record at the head of the stream is parsed first;
the parse continues on the bytes after it, whatever follows. -/
theorem records_cons (b more : ByteArray) (long : 8 ≤ b.size)
    (magic : b.extract 0 3 = "ZG1".toUTF8)
    (full : 8 + Hpke.fromBE (b.extract 4 8) ≤ b.size) :
    records (b ++ more) =
      ⟨b[3]!, b.extract 8 (8 + Hpke.fromBE (b.extract 4 8))⟩ ::
        records (b.extract (8 + Hpke.fromBE (b.extract 4 8)) b.size ++ more) := by
  generalize hn : Hpke.fromBE (b.extract 4 8) = n at full ⊢
  let c := b ++ more
  have csize : c.size = b.size + more.size := ByteArray.size_append ..
  obtain ⟨fuel, hfuel⟩ : ∃ fuel, c.size / 8 = fuel + 1 := ⟨c.size / 8 - 1, by omega⟩
  unfold records
  change records.go c (c.size / 8) 0 = _
  rw [hfuel]
  simp only [records.go, Id.run]
  have magic' : c.extract 0 3 = "ZG1".toUTF8 := by
    rw [show c = b ++ more from rfl, extract_before b more (by omega), magic]
  have len' : c.extract (0+4) (0+8) = b.extract 4 8 := extract_before b more (by omega)
  have body' : c.extract (0+8) (0+8+n) = b.extract 8 (8+n) := by
    simp only [Nat.zero_add]; exact extract_before b more full
  have byte : c[0+3]! = b[3]! := by
    rw [getElem!_pos c _ (by omega), ByteArray.getElem_append_left (by omega), getElem!_pos b _ (by omega)]
  simp only [show ¬ (0 + 8 > c.size) by omega, magic', bne_self_eq_false, Bool.or_false, len', hn,
    show ¬ (0 + 8 + n > c.size) by omega, decide_false, Bool.false_eq_true, ite_false, body', byte,
    List.cons.injEq, true_and]
  -- Shift the rest of the parse to the suffix after this record.
  have rest : c.extract (8 + n) c.size = b.extract (8 + n) b.size ++ more := by
    rw [show c = b ++ more from rfl, ByteArray.extract_append, Nat.sub_eq_zero_of_le full]
    congr 1
    · rw [ByteArray.size_append]
      exact extract_clamp b _ _ (by omega)
    · rw [ByteArray.size_append]
      have : more.extract 0 (b.size + more.size - b.size) = more := by
        rw [show b.size + more.size - b.size = more.size by omega]
        exact ByteArray.extract_zero_size
      exact this
  have shifted := records_go_shift c (0 + 8 + n) (by omega) fuel 0
  rw [Nat.add_zero] at shifted
  rw [shifted, show 0 + 8 + n = 8 + n by omega, rest]
  have rsize : (b.extract (8 + n) b.size ++ more).size = b.size - (8 + n) + more.size := by
    rw [ByteArray.size_append, ByteArray.size_extract]; omega
  exact congrArg (List.cons _) (records_go_fuel _ _ _ _ (by rw [rsize]; omega) (by rw [rsize]; omega))

end ProvableZdr.Gate.Contracts.Reply
