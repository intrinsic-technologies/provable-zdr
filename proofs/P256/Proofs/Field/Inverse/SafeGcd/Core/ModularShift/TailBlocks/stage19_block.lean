import P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.TailLayout

namespace P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.Tail

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.Refine X86Proofs.PreVMRefine Prelude

attribute [local cfg_eval] Operand.read_reg_get

set_option maxHeartbeats 1800000 in
theorem stage19_block (code : CodeMap) (_hcode : ∀ x ∈ Machine.fnCode, x ∈ code)
    (fr : Activation) (controls : RamState) : (layout fr controls).BlockSimulation code .stage19 := by
  prevm_refine_intro
  have hc := LinearShift.Tail.count_eq shift atom17
  have hd := LinearShift.Tail.count_eq (64 - shift) (by rw [LinearShift.Tail.complement_nat shift atom17]; omega)
  rw [LinearShift.Tail.complement_nat shift atom17] at hd
  have hd8 : shiftCount 64 ((64 : BitVec 8) - shift.setWidth 8) = 64 - shift.toNat := by
    have he : (64 - shift : BitVec 32).setWidth 8 = (64 : BitVec 8) - shift.setWidth 8 := by bv_omega
    rw [← he]; exact hd
  prevm_refine_uir []
  all_goals prevm_refine_lifted [LinearCombination.sbb_low, LinearCombination.sbb_cf, LinearCombination.neg_cf, Correction.widen_low, hc, hd, hd8, v1b1597, mulResult_fst, Correction.addSpec_low, LinearCombination.adcSpec_low, setWidth_mergeGPR8, Correction.low_byte, Correction.byte_extend, v1b18e6, v1b18eb, v1b18f6, v1b18f9, v1b18fd, v1b1903, v1b1909, v1b190c, v1b190f, v1b1912, v1b1915]
  all_goals try prevm_refine_close [outputRegion,LinearCombination.sbb_low, LinearCombination.sbb_cf, LinearCombination.neg_cf, Correction.widen_low, hc, hd, hd8, v1b1597, mulResult_fst, Correction.addSpec_low, LinearCombination.adcSpec_low, setWidth_mergeGPR8, Correction.low_byte, Correction.byte_extend, v1b18e6, v1b18eb, v1b18f6, v1b18f9, v1b18fd, v1b1903, v1b1909, v1b190c, v1b190f, v1b1912, v1b1915, resultWords, resultSign]
  all_goals try simp only [cfg_eval, BitVec.reduceSetWidth, BitVec.reduceSignExtend,
    BitVec.reduceEq, ite_false, ite_true, Value.get_mk_setWidth, BitVec.setWidth_eq]
  all_goals try simp only [Bool.beq_eq_decide_eq]
  all_goals try (first | modular_stack_store fr mem _hcode | shift_output_store fr mem _hcode | bv_omega)


end P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.Tail
