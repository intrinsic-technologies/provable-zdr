import AesGcm.Proofs.Machine.Runtime.Tactics

namespace AesGcm.Proofs.Machine.GHASHUpdate
open _root_.AesGcm.CFG _root_.X86Proofs

theorem word64_eq_of_bytes (a b : BitVec 64)
    (h : ∀ i : Fin 8, a.extractLsb' (8*i.val) 8 = b.extractLsb' (8*i.val) 8) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have he := congrArg (fun v : BitVec 8 => v.getLsbD (k % 8)) (h ⟨k / 8, by omega⟩)
  simp only [BitVec.getLsbD_extractLsb', show k % 8 < 8 by omega,
    decide_true, Bool.true_and, show 8*(k/8)+k%8 = k by omega] at he
  exact he

theorem bswap64_extract_byte (x : BitVec 64) (i : Nat) (hi : i < 8) :
    (bswapSpec x).extractLsb' (8*i) 8 = x.extractLsb' (8*(7-i)) 8 := by
  have hh := lane_ofLanes (n := 64) (w := 8) (fun j => lane 8 x (7-j)) i hi
  unfold bswapSpec
  simp only [Nat.reduceDiv, Nat.reduceSub]
  rw [Nat.mul_comm 8 i, Nat.mul_comm 8 (7-i)]
  exact hh

theorem rotate16_extract_low (x : BitVec 16) :
    (x.rotateLeft 8).extractLsb' 0 8 = x.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_rotateLeft, Nat.reduceMod,
    Nat.zero_add, hi, decide_true, Bool.true_and, ite_true, Nat.reduceSub]

theorem rotate16_extract_high (x : BitVec 16) :
    (x.rotateLeft 8).extractLsb' 8 8 = x.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_rotateLeft, Nat.reduceMod,
    hi, decide_true, Bool.true_and, show ¬8+i<8 by omega, ite_false,
    show 8+i<16 by omega, Nat.add_sub_cancel_left, Nat.zero_add]

end AesGcm.Proofs.Machine.GHASHUpdate
