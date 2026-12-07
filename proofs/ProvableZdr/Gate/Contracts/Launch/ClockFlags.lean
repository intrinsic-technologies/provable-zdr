import ProvableZdr.Spec.Gate.Session
import ProvableZdr.Gate.Frozen
import X86Proofs.Instructions.Imul.Operation
import X86Proofs.Instructions.Add.Operation
namespace ProvableZdr.Gate.Proof
open X86Proofs

private theorem fits_iff (bits : BitVec 64) (n : Int)
    (small : -(2^63 : Int) ≤ n → n < 2^63 → bits.toInt = n) :
    bits.toInt = n ↔ -(2^63 : Int) ≤ n ∧ n < 2^63 := by
  constructor
  · rintro rfl
    exact ⟨BitVec.le_toInt _, by have := BitVec.toInt_le (x := bits); omega⟩
  · rintro ⟨lo, hi⟩
    exact small lo hi

theorem add_clock_flag (x y : BitVec 64) :
    (addSpec x y).2.OF = false ↔ ¬ x.saddOverflow y := by
  let n := x.toInt + y.toInt
  have fit := fits_iff (x+y) n (by
    intro lo hi
    apply BitVec.toInt_add_of_not_saddOverflow
    unfold BitVec.saddOverflow
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    change ¬(n ≥ (2 : Int)^63 ∨ n < -(2 : Int)^63)
    omega)
  change decide ((x+y).toInt ≠ n) = false ↔
    ¬ ((decide (n ≥ (2 : Int)^63) || decide (n < -(2 : Int)^63)) = true)
  simp only [decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro same
    obtain ⟨lo, hi⟩ := fit.mp (by omega)
    omega
  · intro bound
    exact fun different => different (fit.mpr (by omega))

end ProvableZdr.Gate.Proof
