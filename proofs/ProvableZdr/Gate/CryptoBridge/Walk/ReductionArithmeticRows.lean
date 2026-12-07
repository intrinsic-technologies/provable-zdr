import ProvableZdr.Gate.CryptoBridge.Walk.FieldWordRows

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open X86 X86.Machine X86.UserProcess X86Proofs
attribute [local instance] bodyBindings

theorem reductionInputs :
    Block table 8 32 [(4,.scratch),(7,.output),(6,.left),(1,.right)] [(4,.scratch),(7,.output),(1,.right)] 16 0x113c32 0x113c71 := by
  field_load ⟨0x113c32,4,.base 6 (.d8 8),64,0⟩ from 6 .left + 8
  field_reg 0x113c39
  field_cf 0x113c3d via (setccR8Effect 0x113c39 4 14)
  field_reg 0x113c40
  field_cf 0x113c43 via (adcR64R64Effect 0x113c40 14 2)
  field_reg 0x113c4d
  field_reg 0x113c50
  field_reg 0x113c53
  field_reg 0x113c56
  field_reg 0x113c59
  field_arith .add ⟨0x113c59,4,.base 6 (.d8 24),64,10⟩ from 6 .left + 24
  field_cf 0x113c61 via (adcR64Imm8Effect 0x113c5d 9 0x0)
  field_arith .add ⟨0x113c61,4,.base 6 (.d8 16),64,14⟩ from 6 .left + 16
  field_cf 0x113c69 via (adcR64Imm8Effect 0x113c65 10 0x0)
  apply Block.release (midPtrs := [(4,.scratch),(7,.output),(1,.right)]) (by simp +decide)
  field_load ⟨0x113c69,4,.base 1 (.d8 8),64,12⟩ from 1 .right + 8
  field_cf 0x113c71 via (adcR64Imm8Effect 0x113c6d 9 0x0)
  exact .done

theorem reductionMiddle :
    Block table 8 32 [(4,.scratch),(7,.output),(1,.right)] [(4,.scratch),(7,.output),(1,.right)] 33 0x113c71 0x113ce1 := by
  field_reg 0x113c74
  field_reg 0x113c77
  field_reg 0x113c7b
  field_reg 0x113c7f
  field_reg 0x113c82
  field_reg 0x113c85
  field_reg 0x113c88
  field_arith .add ⟨0x113c88,3,.base 1 .none,64,9⟩ from 1 .right + 0
  field_cf 0x113c8f via (adcR64Imm8Effect 0x113c8b 12 0x0)
  field_cf 0x113c92 via (setccR8Effect 0x113c8f 3 2)
  field_reg 0x113c95
  field_cf 0x113c99 via (adcR64Imm8Effect 0x113c95 8 0x0)
  field_reg 0x113c9c
  field_cf 0x113c9f via (adcR64R64Effect 0x113c9c 15 10)
  field_cf 0x113ca3 via (adcR64Imm8Effect 0x113c9f 9 0x0)
  field_cf 0x113ca7 via (adcR64Imm8Effect 0x113ca3 8 0x0)
  field_reg 0x113cab
  field_reg 0x113cae
  field_reg 0x113cb1
  field_reg 0x113cb5
  field_reg 0x113cb9
  field_reg 0x113cbc
  field_reg 0x113cbf
  field_reg 0x113cc2
  field_reg 0x113cc5
  field_arith .adc ⟨0x113cc5,4,.base 1 (.d8 16),64,13⟩ from 1 .right + 16
  field_cf 0x113ccc via (setccR8Effect 0x113cc9 3 2)
  field_reg 0x113ccf
  field_cf 0x113cd3 via (adcR64Imm8Effect 0x113ccf 6 0x0)
  field_reg 0x113cd6
  field_cf 0x113cd9 via (adcR64R64Effect 0x113cd6 14 9)
  field_cf 0x113cdd via (adcR64Imm8Effect 0x113cd9 8 0x0)
  field_cf 0x113ce1 via (adcR64Imm8Effect 0x113cdd 6 0x0)
  exact .done

theorem reductionFourth :
    Block table 8 32 [(4,.scratch),(7,.output),(1,.right)] [(4,.scratch),(7,.output)] 14 0x113ce1 0x113d10 := by
  field_reg 0x113ce5
  field_reg 0x113ce8
  field_reg 0x113ceb
  field_reg 0x113cef
  field_reg 0x113cf3
  field_reg 0x113cf6
  field_reg 0x113cf9
  field_reg 0x113cfc
  field_arith .adc ⟨0x113cfc,4,.base 1 (.d8 24),64,9⟩ from 1 .right + 24
  apply Block.release (midPtrs := [(4,.scratch),(7,.output)]) (by simp +decide)
  field_cf 0x113d03 via (setccR8Effect 0x113d00 3 1)
  field_reg 0x113d06
  field_cf 0x113d0a via (adcR64Imm8Effect 0x113d06 2 0x0)
  field_reg 0x113d0d
  field_cf 0x113d10 via (adcR64R64Effect 0x113d0d 15 8)
  exact .done

theorem reductionBorrowLow :
    Block table 8 32 [(4,.scratch),(7,.output)] [(4,.scratch),(7,.output)] 21 0x113d10 0x113d5a := by
  field_reg 0x113d15
  field_reg 0x113d18
  field_cf 0x113d1c via (setccR8Effect 0x113d18 4 5)
  field_reg 0x113d1f
  field_reg 0x113d23
  field_store ⟨0x113d23,4,.sib 4 none 0 .none,64,.move (.reg 12)⟩ to 4 .scratch + 0
  field_reg 0x113d2a
  field_reg 0x113d2d
  field_reg 0x113d30
  field_arith .sub ⟨0x113d30,4,.sib 4 none 0 .none,64,8⟩ from 4 .scratch + 0
  field_reg 0x113d38
  field_reg 0x113d3b
  field_reg 0x113d3e
  field_reg 0x113d41
  field_reg 0x113d44
  field_reg 0x113d48
  field_store ⟨0x113d48,4,.sib 4 none 0 .none,64,.move (.reg 15)⟩ to 4 .scratch + 0
  field_reg 0x113d4f
  field_reg 0x113d52
  field_arith .sub ⟨0x113d52,4,.sib 4 none 0 .none,64,10⟩ from 4 .scratch + 0
  field_reg 0x113d5a
  exact .done

theorem reductionBorrowHigh :
    Block table 8 32 [(4,.scratch),(7,.output)] [(4,.scratch),(7,.output)] 31 0x113d5a 0x113dc6 := by
  field_reg 0x113d5d
  field_reg 0x113d61
  field_cf 0x113d64 via (adcR64R64Effect 0x113d61 10 6)
  field_reg 0x113d68
  field_cf 0x113d6c via (adcR64Imm8Effect 0x113d68 6 0x0)
  field_cf 0x113d70 via (adcR64Imm8Effect 0x113d6c 2 0x0)
  field_reg 0x113d74
  field_reg 0x113d77
  field_reg 0x113d7a
  field_reg 0x113d7e
  field_store ⟨0x113d7e,4,.sib 4 none 0 .none,64,.move (.reg 6)⟩ to 4 .scratch + 0
  field_reg 0x113d85
  field_reg 0x113d87
  field_arith .sub ⟨0x113d87,4,.sib 4 none 0 .none,64,6⟩ from 4 .scratch + 0
  field_reg 0x113d8f
  field_reg 0x113d92
  field_reg 0x113d95
  field_reg 0x113d98
  field_reg 0x113d9b
  field_reg 0x113d9f
  field_store ⟨0x113d9f,4,.sib 4 none 0 .none,64,.move (.reg 15)⟩ to 4 .scratch + 0
  field_reg 0x113da6
  field_arith .sub ⟨0x113da6,4,.sib 4 none 0 .none,64,14⟩ from 4 .scratch + 0
  field_reg 0x113dae
  field_reg 0x113db1
  field_reg 0x113db4
  field_cf 0x113db7 via (adcR64R64Effect 0x113db4 1 14)
  field_reg 0x113dbb
  field_store ⟨0x113dbb,4,.sib 4 none 0 .none,64,.move (.reg 1)⟩ to 4 .scratch + 0
  field_reg 0x113dc2
  field_load ⟨0x113dc2,4,.sib 4 none 0 .none,64,1⟩ from 4 .scratch + 0
  exact .done

theorem reductionCorrection :
    Block table 8 32 [(4,.scratch),(7,.output)] [(4,.scratch),(7,.output)] 16 0x113dc6 0x113df9 := by
  field_reg 0x113dc9
  field_reg 0x113dcc
  field_reg 0x113dcf
  field_reg 0x113dd2
  field_reg 0x113dd4
  field_reg 0x113dd7
  field_cf 0x113dda via (setccR8Effect 0x113dd7 3 3)
  field_reg 0x113ddd
  field_reg 0x113de0
  field_cf 0x113de4 via (adcR64Imm8Effect 0x113de0 9 0x0)
  field_cf 0x113de7 via (adcR64R64Effect 0x113de4 3 10)
  field_cf 0x113dea via (adcR64R64Effect 0x113de7 1 6)
  field_store ⟨0x113dea,3,.base 7 .none,64,.move (.reg 2)⟩ to 7 .output + 0
  field_store ⟨0x113ded,4,.base 7 (.d8 8),64,.move (.reg 9)⟩ to 7 .output + 8
  field_store ⟨0x113df1,4,.base 7 (.d8 16),64,.move (.reg 3)⟩ to 7 .output + 16
  field_store ⟨0x113df5,4,.base 7 (.d8 24),64,.move (.reg 1)⟩ to 7 .output + 24
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
