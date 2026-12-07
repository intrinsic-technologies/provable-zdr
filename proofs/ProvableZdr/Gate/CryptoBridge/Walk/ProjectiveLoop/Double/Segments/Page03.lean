import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Syntax

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

theorem span_10624a : SpanRows 0x10624a 12 0x106291 := by
  apply SpanRows.frame
  stack_load ⟨0x10624a,8,.sib 4 none 0 (.d32 416),64,0⟩ at 416
  stack_store ⟨0x106252, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x106257,8,.sib 4 none 0 (.d32 408),64,0⟩ at 408
  stack_store ⟨0x10625f, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x106264,8,.sib 4 none 0 (.d32 392),64,0⟩ at 392
  stack_load ⟨0x10626c,8,.sib 4 none 0 (.d32 400),64,1⟩ at 400
  stack_store ⟨0x106274, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x106279, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x106286
  stack_reg 0x10628b
  stack_reg 0x10628e
  stack_reg 0x106291
  exact .stop

theorem span_106296 : SpanRows 0x106296 3 0x1062a3 := by
  apply SpanRows.frame
  stack_reg 0x10629b
  stack_reg 0x10629e
  stack_reg 0x1062a3
  exact .stop

theorem span_1062a8 : SpanRows 0x1062a8 12 0x1062e3 := by
  apply SpanRows.frame
  stack_load ⟨0x1062a8,8,.sib 4 none 0 (.d32 128),64,0⟩ at 128
  stack_store ⟨0x1062b0, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x1062b5,5,.sib 4 none 0 (.d8 120),64,0⟩ at 120
  stack_store ⟨0x1062ba, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x1062bf,5,.sib 4 none 0 (.d8 104),64,0⟩ at 104
  stack_load ⟨0x1062c4,5,.sib 4 none 0 (.d8 112),64,1⟩ at 112
  stack_store ⟨0x1062c9, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x1062ce, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x1062d8
  stack_reg 0x1062dd
  stack_reg 0x1062e0
  stack_reg 0x1062e3
  exact .stop

theorem span_1062e8 : SpanRows 0x1062e8 4 0x1062f9 := by
  apply SpanRows.frame
  stack_reg 0x1062f0
  stack_reg 0x1062f3
  stack_reg 0x1062f6
  stack_reg 0x1062f9
  exact .stop

theorem span_1062fe : SpanRows 0x1062fe 12 0x106342 := by
  apply SpanRows.frame
  stack_load ⟨0x1062fe,8,.sib 4 none 0 (.d32 448),64,0⟩ at 448
  stack_store ⟨0x106306, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x10630b,8,.sib 4 none 0 (.d32 440),64,0⟩ at 440
  stack_store ⟨0x106313, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x106318,8,.sib 4 none 0 (.d32 424),64,0⟩ at 424
  stack_load ⟨0x106320,8,.sib 4 none 0 (.d32 432),64,1⟩ at 432
  stack_store ⟨0x106328, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x10632d, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x106337
  stack_reg 0x10633c
  stack_reg 0x10633f
  stack_reg 0x106342
  exact .stop

theorem span_106347 : SpanRows 0x106347 3 0x106355 := by
  apply SpanRows.frame
  stack_reg 0x10634f
  stack_reg 0x106352
  stack_reg 0x106355
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
