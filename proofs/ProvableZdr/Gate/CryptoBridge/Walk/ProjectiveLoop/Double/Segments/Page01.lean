import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Syntax

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

theorem span_105f75 : SpanRows 0x105f75 3 0x105f80 := by
  apply SpanRows.frame
  stack_reg 0x105f7a
  stack_reg 0x105f7d
  stack_reg 0x105f80
  exact .stop

theorem span_105f85 : SpanRows 0x105f85 12 0x105fcc := by
  apply SpanRows.frame
  stack_load ⟨0x105f85,8,.sib 4 none 0 (.d32 288),64,0⟩ at 288
  stack_store ⟨0x105f8d, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x105f92,8,.sib 4 none 0 (.d32 280),64,0⟩ at 280
  stack_store ⟨0x105f9a, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x105f9f,8,.sib 4 none 0 (.d32 264),64,0⟩ at 264
  stack_load ⟨0x105fa7,8,.sib 4 none 0 (.d32 272),64,1⟩ at 272
  stack_store ⟨0x105faf, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x105fb4, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x105fc1
  stack_reg 0x105fc6
  stack_reg 0x105fc9
  stack_reg 0x105fcc
  exact .stop

theorem span_105fd1 : SpanRows 0x105fd1 20 0x10604e := by
  apply SpanRows.frame
  stack_load ⟨0x105fd1,8,.sib 4 none 0 (.d32 160),64,0⟩ at 160
  stack_store ⟨0x105fd9, 5, (.sib 4 none 0 (.d8 0x40)), 64, .move (.reg 0)⟩ at 64
  stack_load ⟨0x105fde,8,.sib 4 none 0 (.d32 152),64,0⟩ at 152
  stack_store ⟨0x105fe6, 5, (.sib 4 none 0 (.d8 0x38)), 64, .move (.reg 0)⟩ at 56
  stack_load ⟨0x105feb,8,.sib 4 none 0 (.d32 136),64,0⟩ at 136
  stack_load ⟨0x105ff3,8,.sib 4 none 0 (.d32 144),64,1⟩ at 144
  stack_store ⟨0x105ffb, 5, (.sib 4 none 0 (.d8 0x30)), 64, .move (.reg 1)⟩ at 48
  stack_store ⟨0x106000, 5, (.sib 4 none 0 (.d8 0x28)), 64, .move (.reg 0)⟩ at 40
  stack_load ⟨0x106005,8,.sib 4 none 0 (.d32 320),64,0⟩ at 320
  stack_store ⟨0x10600d, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x106012,8,.sib 4 none 0 (.d32 312),64,0⟩ at 312
  stack_store ⟨0x10601a, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x10601f,8,.sib 4 none 0 (.d32 296),64,0⟩ at 296
  stack_load ⟨0x106027,8,.sib 4 none 0 (.d32 304),64,1⟩ at 304
  stack_store ⟨0x10602f, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x106034, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x106041
  stack_reg 0x106046
  stack_reg 0x10604b
  stack_reg 0x10604e
  exact .stop

theorem span_106053 : SpanRows 0x106053 12 0x10609a := by
  apply SpanRows.frame
  stack_load ⟨0x106053,8,.sib 4 none 0 (.d32 160),64,0⟩ at 160
  stack_store ⟨0x10605b, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x106060,8,.sib 4 none 0 (.d32 152),64,0⟩ at 152
  stack_store ⟨0x106068, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x10606d,8,.sib 4 none 0 (.d32 136),64,0⟩ at 136
  stack_load ⟨0x106075,8,.sib 4 none 0 (.d32 144),64,1⟩ at 144
  stack_store ⟨0x10607d, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x106082, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x10608f
  stack_reg 0x106094
  stack_reg 0x106097
  stack_reg 0x10609a
  exact .stop

theorem span_10609f : SpanRows 0x10609f 12 0x1060e6 := by
  apply SpanRows.frame
  stack_load ⟨0x10609f,8,.sib 4 none 0 (.d32 352),64,0⟩ at 352
  stack_store ⟨0x1060a7, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 0)⟩ at 32
  stack_load ⟨0x1060ac,8,.sib 4 none 0 (.d32 344),64,0⟩ at 344
  stack_store ⟨0x1060b4, 5, (.sib 4 none 0 (.d8 0x18)), 64, .move (.reg 0)⟩ at 24
  stack_load ⟨0x1060b9,8,.sib 4 none 0 (.d32 328),64,0⟩ at 328
  stack_load ⟨0x1060c1,8,.sib 4 none 0 (.d32 336),64,1⟩ at 336
  stack_store ⟨0x1060c9, 5, (.sib 4 none 0 (.d8 0x10)), 64, .move (.reg 1)⟩ at 16
  stack_store ⟨0x1060ce, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 0)⟩ at 8
  stack_reg 0x1060db
  stack_reg 0x1060e0
  stack_reg 0x1060e3
  stack_reg 0x1060e6
  exact .stop

theorem span_1060eb : SpanRows 0x1060eb 3 0x1060f9 := by
  apply SpanRows.frame
  stack_reg 0x1060f3
  stack_reg 0x1060f6
  stack_reg 0x1060f9
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
