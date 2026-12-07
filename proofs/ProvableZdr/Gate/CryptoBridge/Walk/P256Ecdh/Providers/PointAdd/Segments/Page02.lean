import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_105480 : WorkSegment 20 0x105480 0x1054dd := by
  point_left ⟨0x105480,4,.base 3 (.d8 56),64,0⟩, 56, 0x105484
  point_stack_store ⟨0x105484,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105489
  point_left ⟨0x105489,4,.base 3 (.d8 48),64,0⟩, 48, 0x10548d
  point_stack_store ⟨0x10548d,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105492
  point_left ⟨0x105492,4,.base 3 (.d8 32),64,0⟩, 32, 0x105496
  point_left ⟨0x105496,4,.base 3 (.d8 40),64,1⟩, 40, 0x10549a
  point_stack_store ⟨0x10549a,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x10549f
  point_stack_store ⟨0x10549f,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x1054a4
  point_left ⟨0x1054a4,4,.base 3 (.d8 88),64,0⟩, 88, 0x1054a8
  point_stack_store ⟨0x1054a8,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x1054ad
  point_left ⟨0x1054ad,4,.base 3 (.d8 80),64,0⟩, 80, 0x1054b1
  point_stack_store ⟨0x1054b1,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x1054b6
  point_left ⟨0x1054b6,4,.base 3 (.d8 64),64,0⟩, 64, 0x1054ba
  point_left ⟨0x1054ba,4,.base 3 (.d8 72),64,1⟩, 72, 0x1054be
  point_stack_store ⟨0x1054be,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x1054c3
  point_stack_store ⟨0x1054c3,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x1054c8
  point_register 0x1054d0
  point_register 0x1054d5
  point_register 0x1054da
  point_register 0x1054dd
  exact .done

theorem segment_1054e2 : WorkSegment 20 0x1054e2 0x10553f := by
  point_right ⟨0x1054e2,4,.base 14 (.d8 56),64,0⟩, 56, 0x1054e6
  point_stack_store ⟨0x1054e6,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x1054eb
  point_right ⟨0x1054eb,4,.base 14 (.d8 48),64,0⟩, 48, 0x1054ef
  point_stack_store ⟨0x1054ef,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x1054f4
  point_right ⟨0x1054f4,4,.base 14 (.d8 32),64,0⟩, 32, 0x1054f8
  point_right ⟨0x1054f8,4,.base 14 (.d8 40),64,1⟩, 40, 0x1054fc
  point_stack_store ⟨0x1054fc,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105501
  point_stack_store ⟨0x105501,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105506
  point_right ⟨0x105506,4,.base 14 (.d8 88),64,0⟩, 88, 0x10550a
  point_stack_store ⟨0x10550a,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x10550f
  point_right ⟨0x10550f,4,.base 14 (.d8 80),64,0⟩, 80, 0x105513
  point_stack_store ⟨0x105513,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105518
  point_right ⟨0x105518,4,.base 14 (.d8 64),64,0⟩, 64, 0x10551c
  point_right ⟨0x10551c,4,.base 14 (.d8 72),64,1⟩, 72, 0x105520
  point_stack_store ⟨0x105520,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105525
  point_stack_store ⟨0x105525,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x10552a
  point_register 0x105532
  point_register 0x105537
  point_register 0x10553c
  point_register 0x10553f
  exact .done

theorem segment_105544 : WorkSegment 4 0x105544 0x105555 := by
  point_register 0x10554c
  point_register 0x10554f
  point_register 0x105552
  point_register 0x105555
  exact .done

theorem segment_10555a : WorkSegment 20 0x10555a 0x1055ce := by
  point_stack_load ⟨0x10555a,8,.sib 4 none 0 (.d32 128),64,0⟩, 128, 0x105562
  point_stack_store ⟨0x105562,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105567
  point_stack_load ⟨0x105567,5,.sib 4 none 0 (.d8 120),64,0⟩, 120, 0x10556c
  point_stack_store ⟨0x10556c,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105571
  point_stack_load ⟨0x105571,5,.sib 4 none 0 (.d8 104),64,0⟩, 104, 0x105576
  point_stack_load ⟨0x105576,5,.sib 4 none 0 (.d8 112),64,1⟩, 112, 0x10557b
  point_stack_store ⟨0x10557b,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105580
  point_stack_store ⟨0x105580,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105585
  point_stack_load ⟨0x105585,8,.sib 4 none 0 (.d32 192),64,0⟩, 192, 0x10558d
  point_stack_store ⟨0x10558d,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105592
  point_stack_load ⟨0x105592,8,.sib 4 none 0 (.d32 184),64,0⟩, 184, 0x10559a
  point_stack_store ⟨0x10559a,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x10559f
  point_stack_load ⟨0x10559f,8,.sib 4 none 0 (.d32 168),64,0⟩, 168, 0x1055a7
  point_stack_load ⟨0x1055a7,8,.sib 4 none 0 (.d32 176),64,1⟩, 176, 0x1055af
  point_stack_store ⟨0x1055af,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x1055b4
  point_stack_store ⟨0x1055b4,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x1055b9
  point_register 0x1055c1
  point_register 0x1055c6
  point_register 0x1055cb
  point_register 0x1055ce
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
