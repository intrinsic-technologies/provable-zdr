import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Syntax

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

theorem span_105dc3 : SpanRows 0x105dc3 20 0x105e1c := by
  apply SpanRows.point (by decide)
  point_read ⟨0x105dc3,4,.base 3 (.d8 24),64,0⟩ at 24 to 0x105dc7
  point_frame 0x105dcc using stack_store ⟨0x105dc7, 5, (.sib 4 none 0 (.d8 0x40)), 64, .move (.reg 0)⟩ at 64
  point_read ⟨0x105dcc,4,.base 3 (.d8 16),64,0⟩ at 16 to 0x105dd0
  point_frame 0x105dd5 using stack_store ⟨0x105dd0, 5, (.sib 4 none 0 (.d8 0x38)), 64, .move (.reg 0)⟩ at 56
  point_read ⟨0x105dd5,3,.base 3 .none,64,0⟩ at 0 to 0x105dd8
  point_read ⟨0x105dd8,4,.base 3 (.d8 8),64,1⟩ at 8 to 0x105ddc
  point_frame 0x105de1 using stack_store ⟨0x105ddc, 5, (.sib 4 none 0 (.d8 0x30)), 64, .move (.reg 1)⟩ at 48
  point_frame 0x105de6 using stack_store ⟨0x105de1, 5, (.sib 4 none 0 (.d8 0x28)), 64, .move (.reg 0)⟩ at 40
  point_read ⟨0x105de6,4,.base 3 (.d8 56),64,0⟩ at 56 to 0x105dea
  point_frame 0x105def using stack_store ⟨0x105dea, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  point_read ⟨0x105def,4,.base 3 (.d8 48),64,0⟩ at 48 to 0x105df3
  point_frame 0x105df8 using stack_store ⟨0x105df3, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  point_read ⟨0x105df8,4,.base 3 (.d8 32),64,0⟩ at 32 to 0x105dfc
  point_read ⟨0x105dfc,4,.base 3 (.d8 40),64,1⟩ at 40 to 0x105e00
  point_frame 0x105e05 using stack_store ⟨0x105e00, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  point_frame 0x105e0a using stack_store ⟨0x105e05, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  point_frame 0x105e0f using stack_reg 0x105e0f
  point_frame 0x105e14 using stack_reg 0x105e14
  point_frame 0x105e19 using stack_reg 0x105e19
  point_frame 0x105e1c using stack_reg 0x105e1c
  exact .stop

theorem span_105e21 : SpanRows 0x105e21 3 0x105e2f := by
  apply SpanRows.frame
  stack_reg 0x105e29
  stack_reg 0x105e2c
  stack_reg 0x105e2f
  exact .stop

theorem span_105e34 : SpanRows 0x105e34 20 0x105e8d := by
  apply SpanRows.point (by decide)
  point_read ⟨0x105e34,4,.base 3 (.d8 24),64,0⟩ at 24 to 0x105e38
  point_frame 0x105e3d using stack_store ⟨0x105e38, 5, (.sib 4 none 0 (.d8 0x40)), 64, .move (.reg 0)⟩ at 64
  point_read ⟨0x105e3d,4,.base 3 (.d8 16),64,0⟩ at 16 to 0x105e41
  point_frame 0x105e46 using stack_store ⟨0x105e41, 5, (.sib 4 none 0 (.d8 0x38)), 64, .move (.reg 0)⟩ at 56
  point_read ⟨0x105e46,3,.base 3 .none,64,0⟩ at 0 to 0x105e49
  point_read ⟨0x105e49,4,.base 3 (.d8 8),64,1⟩ at 8 to 0x105e4d
  point_frame 0x105e52 using stack_store ⟨0x105e4d, 5, (.sib 4 none 0 (.d8 0x30)), 64, .move (.reg 1)⟩ at 48
  point_frame 0x105e57 using stack_store ⟨0x105e52, 5, (.sib 4 none 0 (.d8 0x28)), 64, .move (.reg 0)⟩ at 40
  point_read ⟨0x105e57,4,.base 3 (.d8 88),64,0⟩ at 88 to 0x105e5b
  point_frame 0x105e60 using stack_store ⟨0x105e5b, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  point_read ⟨0x105e60,4,.base 3 (.d8 80),64,0⟩ at 80 to 0x105e64
  point_frame 0x105e69 using stack_store ⟨0x105e64, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  point_read ⟨0x105e69,4,.base 3 (.d8 64),64,0⟩ at 64 to 0x105e6d
  point_read ⟨0x105e6d,4,.base 3 (.d8 72),64,1⟩ at 72 to 0x105e71
  point_frame 0x105e76 using stack_store ⟨0x105e71, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  point_frame 0x105e7b using stack_store ⟨0x105e76, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  point_frame 0x105e80 using stack_reg 0x105e80
  point_frame 0x105e85 using stack_reg 0x105e85
  point_frame 0x105e8a using stack_reg 0x105e8a
  point_frame 0x105e8d using stack_reg 0x105e8d
  exact .stop

theorem span_105e92 : SpanRows 0x105e92 2 0x105e9d := by
  apply SpanRows.frame
  stack_reg 0x105e9a
  stack_reg 0x105e9d
  exact .stop

theorem span_105ea2 : SpanRows 0x105ea2 20 0x105f24 := by
  apply SpanRows.frame
  stack_load ⟨0x105ea2,8,.sib 4 none 0 (.d32 192),64,0⟩ at 192
  stack_store ⟨0x105eaa, 5, (.sib 4 none 0 (.d8 0x40)), 64, .move (.reg 0)⟩ at 64
  stack_load ⟨0x105eaf,8,.sib 4 none 0 (.d32 184),64,0⟩ at 184
  stack_store ⟨0x105eb7, 5, (.sib 4 none 0 (.d8 0x38)), 64, .move (.reg 0)⟩ at 56
  stack_load ⟨0x105ebc,8,.sib 4 none 0 (.d32 168),64,0⟩ at 168
  stack_load ⟨0x105ec4,8,.sib 4 none 0 (.d32 176),64,1⟩ at 176
  stack_store ⟨0x105ecc, 5, (.sib 4 none 0 (.d8 0x30)), 64, .move (.reg 1)⟩ at 48
  stack_store ⟨0x105ed1, 5, (.sib 4 none 0 (.d8 0x28)), 64, .move (.reg 0)⟩ at 40
  stack_reg 0x105ee0
  stack_store ⟨0x105ee0, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_reg 0x105eef
  stack_store ⟨0x105eef, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_reg 0x105efe
  stack_store ⟨0x105efe, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 0)⟩ at 16
  stack_reg 0x105f0d
  stack_store ⟨0x105f0d, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 5)⟩ at 8
  stack_reg 0x105f17
  stack_reg 0x105f1c
  stack_reg 0x105f21
  stack_reg 0x105f24
  exact .stop

theorem span_105f29 : SpanRows 0x105f29 12 0x105f70 := by
  apply SpanRows.frame
  stack_load ⟨0x105f29,8,.sib 4 none 0 (.d32 224),64,0⟩ at 224
  stack_store ⟨0x105f31, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x105f36,8,.sib 4 none 0 (.d32 216),64,0⟩ at 216
  stack_store ⟨0x105f3e, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x105f43,8,.sib 4 none 0 (.d32 200),64,0⟩ at 200
  stack_load ⟨0x105f4b,8,.sib 4 none 0 (.d32 208),64,1⟩ at 208
  stack_store ⟨0x105f53, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x105f58, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x105f65
  stack_reg 0x105f6a
  stack_reg 0x105f6d
  stack_reg 0x105f70
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
