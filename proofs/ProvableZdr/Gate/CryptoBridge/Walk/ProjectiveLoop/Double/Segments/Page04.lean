import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Syntax

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

theorem span_10635a : SpanRows 0x10635a 20 0x1063b4 := by
  apply SpanRows.point (by decide)
  point_read ⟨0x10635a,4,.base 3 (.d8 56),64,0⟩ at 56 to 0x10635e
  point_frame 0x106363 using stack_store ⟨0x10635e, 5, (.sib 4 none 0 (.d8 0x40)), 64, .move (.reg 0)⟩ at 64
  point_read ⟨0x106363,4,.base 3 (.d8 48),64,0⟩ at 48 to 0x106367
  point_frame 0x10636c using stack_store ⟨0x106367, 5, (.sib 4 none 0 (.d8 0x38)), 64, .move (.reg 0)⟩ at 56
  point_read ⟨0x10636c,4,.base 3 (.d8 32),64,0⟩ at 32 to 0x106370
  point_read ⟨0x106370,4,.base 3 (.d8 40),64,1⟩ at 40 to 0x106374
  point_frame 0x106379 using stack_store ⟨0x106374, 5, (.sib 4 none 0 (.d8 0x30)), 64, .move (.reg 1)⟩ at 48
  point_frame 0x10637e using stack_store ⟨0x106379, 5, (.sib 4 none 0 (.d8 0x28)), 64, .move (.reg 0)⟩ at 40
  point_read ⟨0x10637e,4,.base 3 (.d8 88),64,0⟩ at 88 to 0x106382
  point_frame 0x106387 using stack_store ⟨0x106382, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  point_read ⟨0x106387,4,.base 3 (.d8 80),64,0⟩ at 80 to 0x10638b
  point_frame 0x106390 using stack_store ⟨0x10638b, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  point_read ⟨0x106390,4,.base 3 (.d8 64),64,0⟩ at 64 to 0x106394
  point_read ⟨0x106394,4,.base 3 (.d8 72),64,1⟩ at 72 to 0x106398
  point_frame 0x10639d using stack_store ⟨0x106398, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  point_frame 0x1063a2 using stack_store ⟨0x10639d, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  point_frame 0x1063a7 using stack_reg 0x1063a7
  point_frame 0x1063ac using stack_reg 0x1063ac
  point_frame 0x1063b1 using stack_reg 0x1063b1
  point_frame 0x1063b4 using stack_reg 0x1063b4
  exact .stop

theorem span_1063b9 : SpanRows 0x1063b9 3 0x1063c7 := by
  apply SpanRows.frame
  stack_reg 0x1063c1
  stack_reg 0x1063c4
  stack_reg 0x1063c7
  exact .stop

theorem span_1063cc : SpanRows 0x1063cc 12 0x106410 := by
  apply SpanRows.frame
  stack_load ⟨0x1063cc,8,.sib 4 none 0 (.d32 512),64,0⟩ at 512
  stack_store ⟨0x1063d4, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x1063d9,8,.sib 4 none 0 (.d32 504),64,0⟩ at 504
  stack_store ⟨0x1063e1, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x1063e6,8,.sib 4 none 0 (.d32 488),64,0⟩ at 488
  stack_load ⟨0x1063ee,8,.sib 4 none 0 (.d32 496),64,1⟩ at 496
  stack_store ⟨0x1063f6, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x1063fb, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x106405
  stack_reg 0x10640a
  stack_reg 0x10640d
  stack_reg 0x106410
  exact .stop

theorem span_106415 : SpanRows 0x106415 3 0x106428 := by
  apply SpanRows.frame
  stack_reg 0x10641d
  stack_reg 0x106425
  stack_reg 0x106428
  exact .stop

theorem span_10642d : SpanRows 0x10642d 4 0x106440 := by
  apply SpanRows.frame
  stack_reg 0x106432
  stack_reg 0x106435
  stack_reg 0x106438
  stack_reg 0x106440
  exact .stop

theorem span_106445 : SpanRows 0x106445 3 0x106450 := by
  apply SpanRows.frame
  stack_reg 0x10644a
  stack_reg 0x10644d
  stack_reg 0x106450
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
