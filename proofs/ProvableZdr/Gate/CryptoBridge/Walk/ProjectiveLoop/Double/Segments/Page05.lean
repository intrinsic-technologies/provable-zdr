import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Syntax

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

theorem span_106455 : SpanRows 0x106455 2 0x10645d := by
  apply SpanRows.frame
  stack_reg 0x10645a
  stack_reg 0x10645d
  exact .stop

theorem span_106462 : SpanRows 0x106462 24 0x1064e5 := by
  apply SpanRows.point (by decide)
  point_frame 0x10646a using stack_load ⟨0x106462,8,.sib 4 none 0 (.d32 256),64,0⟩ at 256
  point_write ⟨0x10646a, 4, (.base 3 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24 to 0x10646e
  point_frame 0x106476 using stack_load ⟨0x10646e,8,.sib 4 none 0 (.d32 248),64,0⟩ at 248
  point_write ⟨0x106476, 4, (.base 3 (.d8 0x10)), 64, .move (.reg 0)⟩ at 16 to 0x10647a
  point_frame 0x106482 using stack_load ⟨0x10647a,8,.sib 4 none 0 (.d32 232),64,0⟩ at 232
  point_frame 0x10648a using stack_load ⟨0x106482,8,.sib 4 none 0 (.d32 240),64,1⟩ at 240
  point_write ⟨0x10648a, 4, (.base 3 (.d8 0x8)), 64, .move (.reg 1)⟩ at 8 to 0x10648e
  point_write ⟨0x10648e, 3, (.base 3 .none), 64, .move (.reg 0)⟩ at 0 to 0x106491
  point_frame 0x106499 using stack_load ⟨0x106491,8,.sib 4 none 0 (.d32 456),64,0⟩ at 456
  point_frame 0x1064a1 using stack_load ⟨0x106499,8,.sib 4 none 0 (.d32 464),64,1⟩ at 464
  point_write ⟨0x1064a1, 4, (.base 3 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32 to 0x1064a5
  point_write ⟨0x1064a5, 4, (.base 3 (.d8 0x28)), 64, .move (.reg 1)⟩ at 40 to 0x1064a9
  point_frame 0x1064b1 using stack_load ⟨0x1064a9,8,.sib 4 none 0 (.d32 472),64,0⟩ at 472
  point_write ⟨0x1064b1, 4, (.base 3 (.d8 0x30)), 64, .move (.reg 0)⟩ at 48 to 0x1064b5
  point_frame 0x1064bd using stack_load ⟨0x1064b5,8,.sib 4 none 0 (.d32 480),64,0⟩ at 480
  point_write ⟨0x1064bd, 4, (.base 3 (.d8 0x38)), 64, .move (.reg 0)⟩ at 56 to 0x1064c1
  point_frame 0x1064c6 using stack_load ⟨0x1064c1,5,.sib 4 none 0 (.d8 72),64,0⟩ at 72
  point_frame 0x1064cb using stack_load ⟨0x1064c6,5,.sib 4 none 0 (.d8 80),64,1⟩ at 80
  point_write ⟨0x1064cb, 4, (.base 3 (.d8 0x40)), 64, .move (.reg 0)⟩ at 64 to 0x1064cf
  point_write ⟨0x1064cf, 4, (.base 3 (.d8 0x48)), 64, .move (.reg 1)⟩ at 72 to 0x1064d3
  point_frame 0x1064d8 using stack_load ⟨0x1064d3,5,.sib 4 none 0 (.d8 88),64,0⟩ at 88
  point_write ⟨0x1064d8, 4, (.base 3 (.d8 0x50)), 64, .move (.reg 0)⟩ at 80 to 0x1064dc
  point_frame 0x1064e1 using stack_load ⟨0x1064dc,5,.sib 4 none 0 (.d8 96),64,0⟩ at 96
  point_write ⟨0x1064e1, 4, (.base 3 (.d8 0x58)), 64, .move (.reg 0)⟩ at 88 to 0x1064e5
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
