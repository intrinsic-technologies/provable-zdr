import P256.Proofs.Common.Instructions.Carry.Spec
set_option autoImplicit false

namespace P256.Proofs.Common.Instructions.Carry

open X86 X86.Helpers X86Proofs

theorem add_with_carry {n : Nat} (hn : 4 ≤ n) (x y : BitVec n) (c : BitVec 1) :
    Add (size := n) x y c = .ok
      ((adcSpec x y c).1, BitVec.ofBool (adcSpec x y c).2.CF,
        BitVec.ofBool (adcSpec x y c).2.OF, BitVec.ofBool (adcSpec x y c).2.AF) := by
  simp (disch := omega) only [x86_runtime, X86.Helpers.Add, Int.natCast_nonneg, decide_true, assert_of_true,
    Int.toNat_natCast, Std.le_refl,
    Bool.and_self, Runtime.Unsigned, Int.toNat_one, Int.toNat_zero, Int.pow_zero,
    Int.ediv_one, bind_pure_comp, map_pure, Int.reduceSub, Int.reduceAdd,
    Int.zero_le_ofNat, Int.zero_add, show (4 : Int) ≤ n by omega,
    Int.reduceToNat, Int.sub_zero, beq_iff_eq, BitVec.ofNat_eq_ofNat,
    Runtime.Signed, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.reducePow,
    Int.natCast_emod, Int.cast_ofNat_Int, adcSpec, ne_eq, decide_not]
  rw [ite_zero_one, ite_zero_one, ite_zero_one]
  rfl

theorem readCF_run {σ : Type} (s : State σ) :
    RFLAGS.CF.run s = (.ok (s.RFLAGS.extractLsb' 0 1), s) := by rfl

theorem adc_operation {σ : Type} (s : X86.State σ) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (x y : BitVec n) :
    (X86.Instructions.Operations.ADC n x y).run s =
      let (r, flags) := adcSpec x y (s.RFLAGS.extractLsb' 0 1)
      (.ok r, setFlags s flags) := by
  rcases hn with rfl | rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.ADC
    spec_bind_rfl
    spec_bind_with readCF_run s
    simp (disch := decide) only [add_with_carry, isParityEven8_run]
    repeat spec_bind_rfl
    simp only [bitSlice_get_bitVec, Int.cast_ofNat_Int, adcSpec, Int.reduceToNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero, Nat.pow_one, Int.natCast_emod, ne_eq, decide_not,
      BitVec.extractLsb'_eq_self, Nat.reducePow, BitVec.ofNat_eq_ofNat, beq_zero_eq_decide,
      Int.reduceSub, Int.toNat_one, Nat.reduceAdd, extractLsb'_msb, decide_eq_true_eq,
      Int.toNat_zero, specM_pure_run, setFlags, StatusFlags.store]
    repeat rw [ite_one_zero]
    simp only [Bool.decide_eq_true]

end P256.Proofs.Common.Instructions.Carry
