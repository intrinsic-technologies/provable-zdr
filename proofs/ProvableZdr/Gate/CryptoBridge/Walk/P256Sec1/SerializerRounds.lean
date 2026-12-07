import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerCarry

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open RegisterEffect
attribute [local instance] bodyBindings

local macro "preserves_limb" : tactic =>
  `(tactic| exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)

local macro "limb_move " pc:term : tactic =>
  `(tactic| apply CarryBlock.registers (next := $pc) (action := .keep) (by check_register_row)
    (fun _ h => h) (by preserves_limb))

local macro "limb_arithmetic " pc:term : tactic =>
  `(tactic| apply CarryBlock.registers (next := $pc) (action := .write Carry) (by
      apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) rfl
      intro r
      exact ⟨_,rfl,fun _ h => by cases h; rfl⟩)
    (fun _ h => h) (by preserves_limb))

local macro "limb_setb " start:num " to " pc:num " using " effect:term : tactic =>
  `(tactic| apply CarryBlock.carry (next := $pc) (action := .keep)
    (CarryRow.register (tbl := table) (pc := $start) (next := $pc) (action := .keep) $effect
      rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl)
    (fun _ h => h) (by preserves_limb))

local macro "limb_adc " start:num " to " pc:num " using " effect:term : tactic =>
  `(tactic| apply CarryBlock.carry (next := $pc) (action := .write Carry)
    (CarryRow.register (tbl := table) (pc := $start) (next := $pc) (action := .write Carry) $effect
      rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => ⟨_,rfl,fun _ h => by cases h; rfl⟩) (fun _ => rfl) rfl)
    (fun _ h => h) (by preserves_limb))

theorem serializerXRoundOne : CarryBlock table 23 0x110db3 0x110e03 := by
  limb_setb 0x110db3 to 0x110db7 using (setccR8Effect 0x110db3 4 15)
  limb_move 0x110dbe
  limb_move 0x110dc1
  limb_arithmetic 0x110dc4
  limb_arithmetic 0x110dc7
  limb_adc 0x110dc7 to 0x110dca using (adcR64R64Effect 0x110dc7 15 2)
  limb_move 0x110dcf
  limb_move 0x110dd2
  limb_arithmetic 0x110dd5
  limb_move 0x110dd8
  limb_move 0x110ddb
  limb_arithmetic 0x110dde
  limb_adc 0x110dde to 0x110de2 using (adcR64Imm8Effect 0x110dde 10 0x0)
  limb_move 0x110de5
  limb_arithmetic 0x110de8
  limb_move 0x110deb
  limb_move 0x110dee
  limb_arithmetic 0x110df1
  limb_adc 0x110df1 to 0x110df5 using (adcR64Imm8Effect 0x110df1 11 0x0)
  limb_arithmetic 0x110df8
  limb_adc 0x110df8 to 0x110dfb using (adcR64R64Effect 0x110df8 10 9)
  limb_adc 0x110dfb to 0x110dff using (adcR64Imm8Effect 0x110dfb 6 0x0)
  limb_adc 0x110dff to 0x110e03 using (adcR64Imm8Effect 0x110dff 11 0x0)
  exact .stop

theorem serializerXRoundTwoStart : CarryBlock table 1 0x110e03 0x110e05 := by
  limb_arithmetic 0x110e05
  exact .stop

theorem serializerXRoundTwo : CarryBlock table 23 0x110e09 0x110e59 := by
  limb_setb 0x110e09 to 0x110e0c using (setccR8Effect 0x110e09 3 1)
  limb_move 0x110e0f
  limb_move 0x110e16
  limb_arithmetic 0x110e19
  limb_arithmetic 0x110e1c
  limb_adc 0x110e1c to 0x110e1f using (adcR64R64Effect 0x110e1c 1 2)
  limb_move 0x110e22
  limb_move 0x110e28
  limb_arithmetic 0x110e2b
  limb_move 0x110e2e
  limb_move 0x110e31
  limb_arithmetic 0x110e34
  limb_adc 0x110e34 to 0x110e38 using (adcR64Imm8Effect 0x110e34 12 0x0)
  limb_move 0x110e3b
  limb_arithmetic 0x110e3e
  limb_move 0x110e41
  limb_move 0x110e44
  limb_arithmetic 0x110e47
  limb_adc 0x110e47 to 0x110e4b using (adcR64Imm8Effect 0x110e47 10 0x0)
  limb_arithmetic 0x110e4e
  limb_adc 0x110e4e to 0x110e51 using (adcR64R64Effect 0x110e4e 12 6)
  limb_adc 0x110e51 to 0x110e55 using (adcR64Imm8Effect 0x110e51 8 0x0)
  limb_adc 0x110e55 to 0x110e59 using (adcR64Imm8Effect 0x110e55 10 0x0)
  exact .stop

theorem serializerXRoundThreeStart : CarryBlock table 1 0x110e59 0x110e5b := by
  limb_arithmetic 0x110e5b
  exact .stop

theorem serializerXRoundThree : CarryBlock table 22 0x110e5f 0x110ea5 := by
  limb_setb 0x110e5f to 0x110e62 using (setccR8Effect 0x110e5f 3 1)
  limb_move 0x110e65
  limb_arithmetic 0x110e68
  limb_arithmetic 0x110e6b
  limb_adc 0x110e6b to 0x110e6e using (adcR64R64Effect 0x110e6b 1 2)
  limb_move 0x110e71
  limb_arithmetic 0x110e74
  limb_move 0x110e77
  limb_move 0x110e7a
  limb_arithmetic 0x110e7d
  limb_adc 0x110e7d to 0x110e81 using (adcR64Imm8Effect 0x110e7d 15 0x0)
  limb_move 0x110e84
  limb_move 0x110e87
  limb_arithmetic 0x110e8a
  limb_move 0x110e8d
  limb_move 0x110e90
  limb_arithmetic 0x110e93
  limb_adc 0x110e93 to 0x110e97 using (adcR64Imm8Effect 0x110e93 13 0x0)
  limb_arithmetic 0x110e9a
  limb_adc 0x110e9a to 0x110e9d using (adcR64R64Effect 0x110e9a 15 8)
  limb_adc 0x110e9d to 0x110ea1 using (adcR64Imm8Effect 0x110e9d 12 0x0)
  limb_adc 0x110ea1 to 0x110ea5 using (adcR64Imm8Effect 0x110ea1 13 0x0)
  exact .stop

theorem serializerYInitial : CarryBlock table 8 0x110ea9 0x110ec2 := by
  limb_move 0x110eac
  limb_move 0x110eaf
  limb_arithmetic 0x110eb3
  limb_arithmetic 0x110eb6
  limb_move 0x110eb9
  limb_move 0x110ebc
  limb_arithmetic 0x110ec0
  limb_arithmetic 0x110ec2
  exact .stop

theorem serializerYRoundOne : CarryBlock table 25 0x110ec6 0x110f21 := by
  limb_setb 0x110ec6 to 0x110ec9 using (setccR8Effect 0x110ec6 3 1)
  limb_move 0x110ecc
  limb_move 0x110ed3
  limb_arithmetic 0x110ed6
  limb_arithmetic 0x110ed9
  limb_adc 0x110ed9 to 0x110edc using (adcR64R64Effect 0x110ed9 1 2)
  limb_move 0x110edf
  limb_move 0x110ee4
  limb_arithmetic 0x110ee7
  limb_move 0x110eea
  limb_move 0x110eed
  limb_arithmetic 0x110ef0
  limb_adc 0x110ef0 to 0x110ef4 using (adcR64Imm8Effect 0x110ef0 10 0x0)
  limb_move 0x110ef7
  limb_move 0x110f01
  limb_arithmetic 0x110f04
  limb_move 0x110f07
  limb_move 0x110f0a
  limb_arithmetic 0x110f0d
  limb_adc 0x110f0d to 0x110f11 using (adcR64Imm8Effect 0x110f0d 11 0x0)
  limb_arithmetic 0x110f14
  limb_adc 0x110f14 to 0x110f17 using (adcR64R64Effect 0x110f14 10 9)
  limb_adc 0x110f17 to 0x110f1b using (adcR64Imm8Effect 0x110f17 6 0x0)
  limb_adc 0x110f1b to 0x110f1f using (adcR64Imm8Effect 0x110f1b 11 0x0)
  limb_arithmetic 0x110f21
  exact .stop

theorem serializerYRoundTwo : CarryBlock table 25 0x110f25 0x110f80 := by
  limb_setb 0x110f25 to 0x110f28 using (setccR8Effect 0x110f25 3 1)
  limb_move 0x110f2b
  limb_move 0x110f32
  limb_arithmetic 0x110f35
  limb_arithmetic 0x110f38
  limb_adc 0x110f38 to 0x110f3b using (adcR64R64Effect 0x110f38 1 2)
  limb_move 0x110f3e
  limb_move 0x110f43
  limb_arithmetic 0x110f46
  limb_move 0x110f49
  limb_move 0x110f4c
  limb_arithmetic 0x110f4f
  limb_adc 0x110f4f to 0x110f53 using (adcR64Imm8Effect 0x110f4f 5 0x0)
  limb_move 0x110f56
  limb_move 0x110f60
  limb_arithmetic 0x110f63
  limb_move 0x110f66
  limb_move 0x110f69
  limb_arithmetic 0x110f6c
  limb_adc 0x110f6c to 0x110f70 using (adcR64Imm8Effect 0x110f6c 10 0x0)
  limb_arithmetic 0x110f73
  limb_adc 0x110f73 to 0x110f76 using (adcR64R64Effect 0x110f73 5 6)
  limb_adc 0x110f76 to 0x110f7a using (adcR64Imm8Effect 0x110f76 8 0x0)
  limb_adc 0x110f7a to 0x110f7e using (adcR64Imm8Effect 0x110f7a 10 0x0)
  limb_arithmetic 0x110f80
  exact .stop

theorem serializerYRoundThree : CarryBlock table 22 0x110f89 0x110fdc := by
  limb_setb 0x110f89 to 0x110f8c using (setccR8Effect 0x110f89 3 1)
  limb_move 0x110f8f
  limb_move 0x110f96
  limb_arithmetic 0x110f99
  limb_arithmetic 0x110f9c
  limb_adc 0x110f9c to 0x110f9f using (adcR64R64Effect 0x110f9c 1 2)
  limb_move 0x110fa2
  limb_move 0x110fa7
  limb_arithmetic 0x110faa
  limb_move 0x110fad
  limb_move 0x110fb0
  limb_arithmetic 0x110fb3
  limb_adc 0x110fb3 to 0x110fb7 using (adcR64Imm8Effect 0x110fb3 11 0x0)
  limb_move 0x110fba
  limb_move 0x110fc4
  limb_arithmetic 0x110fc7
  limb_arithmetic 0x110fca
  limb_adc 0x110fca to 0x110fce using (adcR64Imm8Effect 0x110fca 2 0x0)
  limb_arithmetic 0x110fd1
  limb_adc 0x110fd1 to 0x110fd4 using (adcR64R64Effect 0x110fd1 11 8)
  limb_adc 0x110fd4 to 0x110fd8 using (adcR64Imm8Effect 0x110fd4 0 0x0)
  limb_adc 0x110fd8 to 0x110fdc using (adcR64Imm8Effect 0x110fd8 2 0x0)
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
