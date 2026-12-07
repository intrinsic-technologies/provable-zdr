import ProvableZdr.Llama2c.Basic.Common
import X86Proofs.Instructions.Idiv.Operation
import X86Proofs.Instructions.Cwd.Operation

namespace ProvableZdr.Llama2c.Compute
open X86 X86.Machine X86Proofs

/-- CDQ; IDIV with positive signed-32-bit dimensions and nonnegative indices. -/
theorem idivPositive {i d : Nat} (small : i < 2^31) (positive : 0 < d) (divisor : d < 2^31) :
    let x := BitVec.ofNat 32 i
    let y := BitVec.ofNat 32 d
    let top := cwdSpec x ++ x
    IdivDefined top y ∧ idivResult top y = (BitVec.ofNat 32 (i/d), BitVec.ofNat 32 (i%d)) := by
  let x := BitVec.ofNat 32 i
  let y := BitVec.ofNat 32 d
  have nx : x.toNat = i := by change i % 2^32 = _; omega
  have ny : y.toNat = d := by change d % 2^32 = _; omega
  have sx : x.msb = false := by apply BitVec.msb_eq_false_iff_two_mul_lt.mpr; rw [nx]; omega
  have sy : y.msb = false := by apply BitVec.msb_eq_false_iff_two_mul_lt.mpr; rw [ny]; omega
  have iy : y.toInt = (d : Int) := by rw [BitVec.toInt_eq_toNat_of_msb sy,ny]
  have nz : y ≠ 0 := by intro eq; rw [eq] at ny; change 0 = d at ny; omega
  have top : cwdSpec x ++ x = BitVec.ofNat 64 i := by
    rw [show cwdSpec x = 0 from by simp [cwdSpec,sx]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add,nx,BitVec.toNat_ofNat]
    change 0*2^32+i = i % 2^64; omega
  have ni : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have si : (BitVec.ofNat 64 i).msb = false := by apply BitVec.msb_eq_false_iff_two_mul_lt.mpr; rw [ni]; omega
  have ix : (BitVec.ofNat 64 i).toInt = (i : Int) := by rw [BitVec.toInt_eq_toNat_of_msb si,ni]
  change IdivDefined (cwdSpec x ++ x) y ∧ idivResult (cwdSpec x ++ x) y = _
  rw [top]
  simp only [IdivDefined,idivResult,ix,iy]
  have q : (i : Int).tdiv (d : Int) = (↑(i/d) : Int) := by rfl
  have r : (i : Int).tmod (d : Int) = (↑(i%d) : Int) := by rfl
  rw [q,r]
  have limit := Nat.div_le_self i d
  exact ⟨⟨nz,Int.le_trans (by decide : -(2^(32-1 : Nat) : Int) ≤ 0) (Int.natCast_nonneg _),by omega⟩,Prod.ext (BitVec.ofInt_natCast ..) (BitVec.ofInt_natCast ..)⟩

end ProvableZdr.Llama2c.Compute
