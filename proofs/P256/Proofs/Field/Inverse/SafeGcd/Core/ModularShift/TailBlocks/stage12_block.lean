import P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.TailLayout

namespace P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.Tail

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.Refine X86Proofs.PreVMRefine Prelude

attribute [local cfg_eval] Operand.read_reg_get

set_option maxHeartbeats 1800000 in
theorem stage12_block (code : CodeMap) (_hcode : ∀ x ∈ Machine.fnCode, x ∈ code)
    (fr : Activation) (controls : RamState) : (layout fr controls).BlockSimulation code .stage12 := by
  prevm_refine_intro
  have hc := LinearShift.Tail.count_eq shift atom17
  have hd := LinearShift.Tail.count_eq (64 - shift) (by rw [LinearShift.Tail.complement_nat shift atom17]; omega)
  rw [LinearShift.Tail.complement_nat shift atom17] at hd
  have hd8 : shiftCount 64 ((64 : BitVec 8) - shift.setWidth 8) = 64 - shift.toNat := by
    have he : (64 - shift : BitVec 32).setWidth 8 = (64 : BitVec 8) - shift.setWidth 8 := by bv_omega
    rw [← he]; exact hd
  prevm_refine_uir []
  all_goals prevm_refine_lifted [LinearCombination.sbb_low, LinearCombination.sbb_cf, LinearCombination.neg_cf, Correction.widen_low, hc, hd, hd8, v1b1597, mulResult_fst, Correction.addSpec_low, LinearCombination.adcSpec_low, setWidth_mergeGPR8, Correction.low_byte, Correction.byte_extend, v1b17b1, v1b17b4, v1b17b7, v1b17ba, v1b17bd, v1b17c0, v1b17c3, v1b17c6, v1b17c9, v1b17cc, v1b17cf, v1b17d2]
  all_goals try prevm_refine_close [outputRegion,LinearCombination.sbb_low, LinearCombination.sbb_cf, LinearCombination.neg_cf, Correction.widen_low, hc, hd, hd8, v1b1597, mulResult_fst, Correction.addSpec_low, LinearCombination.adcSpec_low, setWidth_mergeGPR8, Correction.low_byte, Correction.byte_extend, v1b17b1, v1b17b4, v1b17b7, v1b17ba, v1b17bd, v1b17c0, v1b17c3, v1b17c6, v1b17c9, v1b17cc, v1b17cf, v1b17d2, resultWords, resultSign]
  all_goals try simp only [cfg_eval, BitVec.reduceSetWidth, BitVec.reduceSignExtend,
    BitVec.reduceEq, ite_false, ite_true, Value.get_mk_setWidth, BitVec.setWidth_eq]
  all_goals try simp only [Bool.beq_eq_decide_eq]
  all_goals try (first | modular_stack_store fr mem _hcode | shift_output_store fr mem _hcode | bv_omega)


end P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.Tail
