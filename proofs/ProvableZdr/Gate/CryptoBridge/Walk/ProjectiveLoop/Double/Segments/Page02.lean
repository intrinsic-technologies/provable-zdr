import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Syntax

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

theorem span_1060fe : SpanRows 0x1060fe 3 0x10610e := by
  apply SpanRows.frame
  stack_reg 0x106103
  stack_reg 0x106106
  stack_reg 0x10610e
  exact .stop

theorem span_106113 : SpanRows 0x106113 12 0x10615a := by
  apply SpanRows.frame
  stack_load ⟨0x106113,8,.sib 4 none 0 (.d32 192),64,0⟩ at 192
  stack_store ⟨0x10611b, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x106120,8,.sib 4 none 0 (.d32 184),64,0⟩ at 184
  stack_store ⟨0x106128, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x10612d,8,.sib 4 none 0 (.d32 168),64,0⟩ at 168
  stack_load ⟨0x106135,8,.sib 4 none 0 (.d32 176),64,1⟩ at 176
  stack_store ⟨0x10613d, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x106142, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x10614f
  stack_reg 0x106154
  stack_reg 0x106157
  stack_reg 0x10615a
  exact .stop

theorem span_10615f : SpanRows 0x10615f 11 0x1061a9 := by
  apply SpanRows.frame
  stack_reg 0x106169
  stack_store ⟨0x106169, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_reg 0x106178
  stack_store ⟨0x106178, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_reg 0x106187
  stack_store ⟨0x106187, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 0)⟩ at 16
  stack_store ⟨0x10618c, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 5)⟩ at 8
  stack_reg 0x106199
  stack_reg 0x10619e
  stack_reg 0x1061a1
  stack_reg 0x1061a9
  exact .stop

theorem span_1061ae : SpanRows 0x1061ae 20 0x10621f := by
  apply SpanRows.frame
  stack_load ⟨0x1061ae,8,.sib 4 none 0 (.d32 128),64,0⟩ at 128
  stack_store ⟨0x1061b6, 5, (.sib 4 none 0 (.d8 0x40)), 64, .move (.reg 0)⟩ at 64
  stack_load ⟨0x1061bb,5,.sib 4 none 0 (.d8 120),64,0⟩ at 120
  stack_store ⟨0x1061c0, 5, (.sib 4 none 0 (.d8 0x38)), 64, .move (.reg 0)⟩ at 56
  stack_load ⟨0x1061c5,5,.sib 4 none 0 (.d8 104),64,0⟩ at 104
  stack_load ⟨0x1061ca,5,.sib 4 none 0 (.d8 112),64,1⟩ at 112
  stack_store ⟨0x1061cf, 5, (.sib 4 none 0 (.d8 0x30)), 64, .move (.reg 1)⟩ at 48
  stack_store ⟨0x1061d4, 5, (.sib 4 none 0 (.d8 0x28)), 64, .move (.reg 0)⟩ at 40
  stack_load ⟨0x1061d9,8,.sib 4 none 0 (.d32 384),64,0⟩ at 384
  stack_store ⟨0x1061e1, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x1061e6,8,.sib 4 none 0 (.d32 376),64,0⟩ at 376
  stack_store ⟨0x1061ee, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x1061f3,8,.sib 4 none 0 (.d32 360),64,0⟩ at 360
  stack_load ⟨0x1061fb,8,.sib 4 none 0 (.d32 368),64,1⟩ at 368
  stack_store ⟨0x106203, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x106208, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x106212
  stack_reg 0x106217
  stack_reg 0x10621c
  stack_reg 0x10621f
  exact .stop

theorem span_106224 : SpanRows 0x106224 4 0x106235 := by
  apply SpanRows.frame
  stack_reg 0x10622c
  stack_reg 0x10622f
  stack_reg 0x106232
  stack_reg 0x106235
  exact .stop

theorem span_10623a : SpanRows 0x10623a 3 0x106245 := by
  apply SpanRows.frame
  stack_reg 0x10623f
  stack_reg 0x106242
  stack_reg 0x106245
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
