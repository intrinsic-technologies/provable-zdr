import ProvableZdr.Llama2c.Compute.Forward.Weights
import ProvableZdr.Llama2c.Img.Evals45
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86Proofs X86Proofs.VM
open Forward (Weight)

/-- The two signed divisions per group take nonnegative 32-bit indices and divisor 64. -/
theorem div64 {i : Nat} (small : i < 2^31) :
    let x := BitVec.ofNat 32 i
    let top := cwdSpec x ++ x
    IdivDefined top (64 : BitVec 32) ∧
      (idivResult top (64 : BitVec 32)).1 = BitVec.ofNat 32 (i/64) := by
  let x := BitVec.ofNat 32 i
  have natx : x.toNat = i := by change i % 2^32 = _; omega
  have sign : x.msb = false := by apply BitVec.msb_eq_false_iff_two_mul_lt.mpr; rw [natx]; omega
  have top : cwdSpec x ++ x = BitVec.ofNat 64 i := by
    rw [show cwdSpec x = 0 from by simp [cwdSpec,sign]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add,natx,BitVec.toNat_ofNat]
    change 0*2^32+i = i % 2^64; omega
  have nat64 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have s64 : (BitVec.ofNat 64 i).msb = false := by apply BitVec.msb_eq_false_iff_two_mul_lt.mpr; rw [nat64]; omega
  have ix : (BitVec.ofNat 64 i).toInt = (i : Int) := by rw [BitVec.toInt_eq_toNat_of_msb s64,nat64]
  change IdivDefined (cwdSpec x ++ x) (64 : BitVec 32) ∧ (idivResult (cwdSpec x ++ x) (64 : BitVec 32)).1 = _
  rw [top]
  simp only [IdivDefined,idivResult,ix,show (64 : BitVec 32).toInt = 64 from rfl]
  change (64 ≠ (0 : BitVec 32) ∧ -2^(32-1 : Nat) ≤ (↑i : Int).tdiv 64 ∧ (↑i : Int).tdiv 64 < 2^(32-1 : Nat)) ∧ _
  have quotient : (↑i : Int).tdiv 64 = (↑(i/64) : Int) := by rfl
  rw [quotient]
  exact ⟨⟨by decide,by omega,by omega⟩,BitVec.ofInt_natCast ..⟩

theorem signExtendIndex {n : Nat} (h : n < 2^31) : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  have msb : (BitVec.ofNat 32 n).msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem scalarOffset (k : Nat) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4*k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 4 k, BitVec.ofNat_mul]; rfl

theorem shape (f : Weight) : f.cols = 4096 ∨ f.cols = 11008 := by cases f <;> decide

theorem rowLimit (f : Weight) : f.rows ≤ 32000 := by cases f <;> decide

theorem groupIndex (f : Weight) {r g : Nat} (row : r < f.rows) (grp : g < f.cols/64) :
    f.qGroup r g < 2^31 ∧ f.qGroup r g / 64 = r*(f.cols/64)+g := by
  have rr := rowLimit f
  unfold Weight.qGroup
  rcases shape f with size|size <;> rw [size] at grp ⊢ <;> constructor <;> omega

theorem addColumn (f : Weight) (row g : Nat) : f.qGroup row g + 64 = f.qGroup row (g+1) := by
  unfold Weight.qGroup
  omega

theorem loopTest (f : Weight) {g : Nat} (grp : g < f.cols/64) :
    let flags := cmpSpec (BitVec.ofNat 32 (f.cols-64)) (BitVec.ofNat 32 (64*(g+1)))
    (flags.SF == flags.OF) = decide (g+1 < f.cols/64) := by
  dsimp only
  rw [X86Proofs.Refine.cmpSpec_ge]
  have value (i : Nat) (small : i < 2^31) : (BitVec.ofNat 32 i).toInt = (i : Int) := by
    have nat : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
    have msb := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [nat]; omega)
    rw [BitVec.toInt_eq_toNat_of_msb msb,nat]
  rcases shape f with h|h <;> rw [h] at grp ⊢ <;> rw [value _ (by omega),value _ (by omega)] <;>
    rw [Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq] <;> omega

end ProvableZdr.Llama2c.Compute.Matmul
