import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

open scoped StackBlock

theorem swapRows : StackBlock table 312 328 13 0x110fdc 0x11100b := by
  stack_reg 0x110fdf
  stack_reg 0x110fe2
  stack_store ⟨0x110fe2,5,.sib 4 none 0 (.d8 88),64,.move (.reg 2)⟩ at 88
  stack_reg 0x110fea
  stack_store ⟨0x110fea,5,.sib 4 none 0 (.d8 96),64,.move (.reg 0)⟩ at 96
  stack_reg 0x110ff2
  stack_store ⟨0x110ff2,5,.sib 4 none 0 (.d8 104),64,.move (.reg 11)⟩ at 104
  stack_reg 0x110ffa
  stack_reg 0x110ffd
  stack_reg 0x111000
  stack_reg 0x111003
  stack_store ⟨0x111003,5,.sib 4 none 0 (.d8 112),64,.move (.reg 6)⟩ at 112
  stack_reg 0x11100b
  exact .stop

theorem encodeRows : StackBlock table 312 328 22 0x111047 0x1110cc := by
  stack_load ⟨0x111047,5,.sib 4 none 0 (.d8 112),64,0⟩ at 112
  stack_store ⟨0x11104c,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩ at 40
  stack_load ⟨0x111051,5,.sib 4 none 0 (.d8 104),64,0⟩ at 104
  stack_store ⟨0x111056,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩ at 32
  stack_load ⟨0x11105b,5,.sib 4 none 0 (.d8 88),64,0⟩ at 88
  stack_load ⟨0x111060,5,.sib 4 none 0 (.d8 96),64,1⟩ at 96
  stack_store ⟨0x111065,5,.sib 4 none 0 (.d8 24),64,.move (.reg 1)⟩ at 24
  stack_store ⟨0x11106a,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩ at 16
  stack_reg 0x111071
  stack_store ⟨0x111071,8,.sib 4 none 0 (.d32 200),64,.move (.reg 13)⟩ at 200
  stack_store ⟨0x111079,8,.sib 4 none 0 (.d32 208),64,.move (.reg 12)⟩ at 208
  stack_store ⟨0x111081,8,.sib 4 none 0 (.d32 216),64,.move (.reg 15)⟩ at 216
  stack_store ⟨0x111089,8,.sib 4 none 0 (.d32 224),64,.move (.reg 3)⟩ at 224
  stack_store ⟨0x111091,7,.sib 4 none 0 (.d32 199),8,.move (.reg 0)⟩ at 199
  stack_load ⟨0x111098,5,.sib 4 none 0 (.d8 16),64,0⟩ at 16
  stack_load ⟨0x11109d,5,.sib 4 none 0 (.d8 24),64,1⟩ at 24
  stack_store ⟨0x1110a2,8,.sib 4 none 0 (.d32 232),64,.move (.reg 0)⟩ at 232
  stack_store ⟨0x1110aa,8,.sib 4 none 0 (.d32 240),64,.move (.reg 1)⟩ at 240
  stack_load ⟨0x1110b2,5,.sib 4 none 0 (.d8 32),64,0⟩ at 32
  stack_store ⟨0x1110b7,8,.sib 4 none 0 (.d32 248),64,.move (.reg 0)⟩ at 248
  stack_load ⟨0x1110bf,5,.sib 4 none 0 (.d8 40),64,0⟩ at 40
  stack_store ⟨0x1110c4,8,.sib 4 none 0 (.d32 256),64,.move (.reg 0)⟩ at 256
  exact .stop

theorem firstZeroRows : StackBlock table 312 328 9 0x1110cc 0x111134 := by
  stack_store ⟨0x1110cc,8,.sib 4 none 0 (.d32 192),8,.move (.imm 0)⟩ at 192
  stack_store ⟨0x1110d4,12,.sib 4 none 0 (.d32 184),64,.move (.imm 0)⟩ at 184
  stack_store ⟨0x1110e0,12,.sib 4 none 0 (.d32 176),64,.move (.imm 0)⟩ at 176
  stack_store ⟨0x1110ec,12,.sib 4 none 0 (.d32 168),64,.move (.imm 0)⟩ at 168
  stack_store ⟨0x1110f8,12,.sib 4 none 0 (.d32 160),64,.move (.imm 0)⟩ at 160
  stack_store ⟨0x111104,12,.sib 4 none 0 (.d32 152),64,.move (.imm 0)⟩ at 152
  stack_store ⟨0x111110,12,.sib 4 none 0 (.d32 144),64,.move (.imm 0)⟩ at 144
  stack_store ⟨0x11111c,12,.sib 4 none 0 (.d32 136),64,.move (.imm 0)⟩ at 136
  stack_store ⟨0x111128,12,.sib 4 none 0 (.d32 128),64,.move (.imm 0)⟩ at 128
  exact .stop

theorem secondZeroRows : StackBlock table 312 328 12 0x111141 0x1111a0 := by
  stack_store ⟨0x111141,5,.sib 4 none 0 (.d8 80),8,.move (.imm 0)⟩ at 80
  stack_store ⟨0x111146,9,.sib 4 none 0 (.d8 72),64,.move (.imm 0)⟩ at 72
  stack_store ⟨0x11114f,9,.sib 4 none 0 (.d8 64),64,.move (.imm 0)⟩ at 64
  stack_store ⟨0x111158,9,.sib 4 none 0 (.d8 56),64,.move (.imm 0)⟩ at 56
  stack_store ⟨0x111161,9,.sib 4 none 0 (.d8 48),64,.move (.imm 0)⟩ at 48
  stack_store ⟨0x11116a,9,.sib 4 none 0 (.d8 40),64,.move (.imm 0)⟩ at 40
  stack_store ⟨0x111173,9,.sib 4 none 0 (.d8 32),64,.move (.imm 0)⟩ at 32
  stack_store ⟨0x11117c,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩ at 24
  stack_store ⟨0x111185,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩ at 16
  stack_reg 0x111190
  stack_reg 0x111195
  stack_reg 0x1111a0
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
