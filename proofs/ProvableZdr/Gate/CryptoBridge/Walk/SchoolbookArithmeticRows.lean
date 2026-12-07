import ProvableZdr.Gate.CryptoBridge.Walk.FieldWordRows

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open X86 X86.Machine X86.UserProcess X86Proofs
attribute [local instance] bodyBindings

theorem schoolbookProducts :
    Block table 88 64 [(4,.scratch),(7,.output),(6,.left),(1,.right)] [(4,.scratch),(7,.output)] 33 0x11c982 0x11c9f6 := by
  field_load ⟨0x11c982,3,.base 1 .none,64,8⟩ from 1 .right + 0
  field_store ⟨0x11c985,5,.sib 4 none 0 (.d8 64),64,.move (.reg 8)⟩ to 4 .scratch + 64
  field_load ⟨0x11c98a,4,.base 1 (.d8 8),64,3⟩ from 1 .right + 8
  field_load ⟨0x11c98e,4,.base 1 (.d8 16),64,9⟩ from 1 .right + 16
  field_load ⟨0x11c992,3,.base 6 .none,64,14⟩ from 6 .left + 0
  field_load ⟨0x11c995,4,.base 6 (.d8 8),64,10⟩ from 6 .left + 8
  field_store ⟨0x11c999,5,.sib 4 none 0 (.d8 8),64,.move (.reg 6)⟩ to 4 .scratch + 8
  field_reg 0x11c9a1
  field_store ⟨0x11c9a1,5,.sib 4 none 0 (.d8 72),64,.move (.reg 3)⟩ to 4 .scratch + 72
  apply Block.release (midPtrs := [(4,.scratch),(7,.output),(1,.right)]) (by simp +decide)
  field_reg 0x11c9a9
  field_reg 0x11c9ac
  field_store ⟨0x11c9ac,4,.sib 4 none 0 .none,64,.move (.reg 0)⟩ to 4 .scratch + 0
  field_reg 0x11c9b3
  field_reg 0x11c9b6
  field_reg 0x11c9b9
  field_store ⟨0x11c9b9,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩ to 4 .scratch + 24
  field_reg 0x11c9c1
  field_reg 0x11c9c4
  field_reg 0x11c9c7
  field_reg 0x11c9ca
  field_load ⟨0x11c9ca,4,.base 1 (.d8 24),64,3⟩ from 1 .right + 24
  apply Block.release (midPtrs := [(4,.scratch),(7,.output)]) (by simp +decide)
  field_reg 0x11c9d1
  field_reg 0x11c9d4
  field_reg 0x11c9d7
  field_store ⟨0x11c9d7,5,.sib 4 none 0 (.d8 80),64,.move (.reg 0)⟩ to 4 .scratch + 80
  field_reg 0x11c9df
  field_reg 0x11c9e2
  field_reg 0x11c9e5
  field_reg 0x11c9e8
  field_reg 0x11c9eb
  field_reg 0x11c9ee
  field_reg 0x11c9f1
  field_store ⟨0x11c9f1,5,.sib 4 none 0 (.d8 16),64,.move (.reg 2)⟩ to 4 .scratch + 16
  exact .done

theorem schoolbookLower :
    Block table 88 64 [(4,.scratch),(7,.output)] [(4,.scratch),(7,.output)] 31 0x11c9f6 0x11ca68 := by
  field_reg 0x11c9f9
  field_cf 0x11c9fc via (adcR64R64Effect 0x11c9f9 15 13)
  field_cf 0x11c9ff via (adcR64R64Effect 0x11c9fc 1 5)
  field_cf 0x11ca03 via (setccR8Effect 0x11c9ff 4 5)
  field_arith .add ⟨0x11ca03,5,.sib 4 none 0 (.d8 24),64,8⟩ from 4 .scratch + 24
  field_store ⟨0x11ca08,5,.sib 4 none 0 (.d8 24),64,.move (.reg 8)⟩ to 4 .scratch + 24
  field_arith .adc ⟨0x11ca0d,4,.sib 4 none 0 .none,64,6⟩ from 4 .scratch + 0
  field_cf 0x11ca15 via (adcR64Imm8Effect 0x11ca11 11 0x0)
  field_reg 0x11ca18
  field_store ⟨0x11ca18,4,.sib 4 none 0 .none,64,.move (.reg 6)⟩ to 4 .scratch + 0
  field_cf 0x11ca20 via (adcR64Imm8Effect 0x11ca1c 11 0x0)
  field_reg 0x11ca23
  field_store ⟨0x11ca23,5,.sib 4 none 0 (.d8 40),64,.move (.reg 9)⟩ to 4 .scratch + 40
  field_reg 0x11ca2b
  field_reg 0x11ca2e
  field_reg 0x11ca31
  field_reg 0x11ca34
  field_reg 0x11ca37
  field_cf 0x11ca3b via (adcR64Imm8Effect 0x11ca37 9 0x0)
  field_reg 0x11ca3e
  field_cf 0x11ca42 via (adcR64Imm8Effect 0x11ca3e 9 0x0)
  field_store ⟨0x11ca42,5,.sib 4 none 0 (.d8 56),64,.move (.reg 3)⟩ to 4 .scratch + 56
  field_reg 0x11ca4a
  field_reg 0x11ca4d
  field_reg 0x11ca50
  field_reg 0x11ca53
  field_reg 0x11ca56
  field_cf 0x11ca5a via (adcR64Imm8Effect 0x11ca56 12 0x0)
  field_reg 0x11ca5e
  field_arith .adc ⟨0x11ca5e,5,.sib 4 none 0 (.d8 16),64,11⟩ from 4 .scratch + 16
  field_load ⟨0x11ca63,5,.sib 4 none 0 (.d8 8),64,6⟩ from 4 .scratch + 8
  exact .done

theorem schoolbookRestore :
    Block table 88 64 [(4,.scratch),(7,.output),(6,.left)] [(4,.scratch),(7,.output),(6,.left)] 2 0x11ca68 0x11ca70 := by
  field_load ⟨0x11ca68,4,.base 6 (.d8 24),64,1⟩ from 6 .left + 24
  field_cf 0x11ca70 via (adcR64Imm8Effect 0x11ca6c 12 0x0)
  exact .done

theorem schoolbookUpperProducts :
    Block table 88 64 [(4,.scratch),(7,.output),(6,.left)] [(4,.scratch),(7,.output)] 27 0x11ca70 0x11cace := by
  field_reg 0x11ca73
  field_reg 0x11ca76
  field_reg 0x11ca79
  field_store ⟨0x11ca79,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩ to 4 .scratch + 16
  field_reg 0x11ca81
  field_reg 0x11ca84
  field_reg 0x11ca87
  field_store ⟨0x11ca87,5,.sib 4 none 0 (.d8 48),64,.move (.reg 0)⟩ to 4 .scratch + 48
  field_load ⟨0x11ca8c,5,.sib 4 none 0 (.d8 72),64,10⟩ from 4 .scratch + 72
  field_reg 0x11ca94
  field_reg 0x11ca97
  field_store ⟨0x11ca97,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩ to 4 .scratch + 32
  field_reg 0x11ca9f
  field_load ⟨0x11ca9f,4,.base 6 (.d8 16),64,14⟩ from 6 .left + 16
  apply Block.release (midPtrs := [(4,.scratch),(7,.output)]) (by simp +decide)
  field_load ⟨0x11caa3,5,.sib 4 none 0 (.d8 64),64,6⟩ from 4 .scratch + 64
  field_reg 0x11caab
  field_reg 0x11caae
  field_reg 0x11cab1
  field_store ⟨0x11cab1,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩ to 4 .scratch + 8
  field_reg 0x11cab9
  field_reg 0x11cabc
  field_reg 0x11cabf
  field_reg 0x11cac2
  field_reg 0x11cac5
  field_reg 0x11cac8
  field_reg 0x11cacb
  field_reg 0x11cace
  exact .done

theorem schoolbookUpperSums :
    Block table 88 64 [(4,.scratch),(7,.output)] [(4,.scratch),(7,.output)] 31 0x11cace 0x11cb43 := by
  field_arith .add ⟨0x11cace,4,.sib 4 none 0 .none,64,10⟩ from 4 .scratch + 0
  field_cf 0x11cad5 via (adcR64R64Effect 0x11cad2 6 1)
  field_cf 0x11cad9 via (adcR64Imm8Effect 0x11cad5 3 0x0)
  field_reg 0x11cadc
  field_cf 0x11cae0 via (adcR64Imm8Effect 0x11cadc 3 0x0)
  field_arith .add ⟨0x11cae0,5,.sib 4 none 0 (.d8 8),64,6⟩ from 4 .scratch + 8
  field_arith .adc ⟨0x11cae5,5,.sib 4 none 0 (.d8 32),64,9⟩ from 4 .scratch + 32
  field_cf 0x11caee via (adcR64Imm8Effect 0x11caea 5 0x0)
  field_load ⟨0x11caee,5,.sib 4 none 0 (.d8 40),64,0⟩ from 4 .scratch + 40
  field_reg 0x11caf6
  field_reg 0x11caf9
  field_reg 0x11cafc
  field_reg 0x11caff
  field_cf 0x11cb03 via (adcR64Imm8Effect 0x11caff 1 0x0)
  field_reg 0x11cb06
  field_cf 0x11cb0a via (adcR64Imm8Effect 0x11cb06 1 0x0)
  field_reg 0x11cb0d
  field_cf 0x11cb11 via (adcR64Imm8Effect 0x11cb0d 5 0x0)
  field_arith .add ⟨0x11cb11,5,.sib 4 none 0 (.d8 48),64,5⟩ from 4 .scratch + 48
  field_cf 0x11cb1a via (adcR64Imm8Effect 0x11cb16 13 0x0)
  field_load ⟨0x11cb1a,5,.sib 4 none 0 (.d8 56),64,0⟩ from 4 .scratch + 56
  field_reg 0x11cb22
  field_reg 0x11cb25
  field_cf 0x11cb29 via (adcR64Imm8Effect 0x11cb25 2 0x0)
  field_reg 0x11cb2c
  field_cf 0x11cb30 via (adcR64Imm8Effect 0x11cb2c 2 0x0)
  field_reg 0x11cb33
  field_cf 0x11cb37 via (adcR64Imm8Effect 0x11cb33 13 0x0)
  field_arith .add ⟨0x11cb37,5,.sib 4 none 0 (.d8 16),64,13⟩ from 4 .scratch + 16
  field_cf 0x11cb40 via (adcR64Imm8Effect 0x11cb3c 15 0x0)
  field_reg 0x11cb43
  exact .done

theorem schoolbookStores :
    Block table 88 64 [(4,.scratch),(7,.output)] [(4,.scratch),(7,.output)] 11 0x11cb43 0x11cb70 := by
  field_load ⟨0x11cb43,5,.sib 4 none 0 (.d8 80),64,1⟩ from 4 .scratch + 80
  field_store ⟨0x11cb48,3,.base 7 .none,64,.move (.reg 1)⟩ to 7 .output + 0
  field_load ⟨0x11cb4b,5,.sib 4 none 0 (.d8 24),64,1⟩ from 4 .scratch + 24
  field_store ⟨0x11cb50,4,.base 7 (.d8 8),64,.move (.reg 1)⟩ to 7 .output + 8
  field_store ⟨0x11cb54,4,.base 7 (.d8 16),64,.move (.reg 10)⟩ to 7 .output + 16
  field_store ⟨0x11cb58,4,.base 7 (.d8 24),64,.move (.reg 6)⟩ to 7 .output + 24
  field_store ⟨0x11cb5c,4,.base 7 (.d8 32),64,.move (.reg 8)⟩ to 7 .output + 32
  field_store ⟨0x11cb60,4,.base 7 (.d8 40),64,.move (.reg 0)⟩ to 7 .output + 40
  field_store ⟨0x11cb64,4,.base 7 (.d8 48),64,.move (.reg 13)⟩ to 7 .output + 48
  field_cf 0x11cb6c via (adcR64Imm8Effect 0x11cb68 15 0x0)
  field_store ⟨0x11cb6c,4,.base 7 (.d8 56),64,.move (.reg 15)⟩ to 7 .output + 56
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
