import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_105261 : WorkSegment 19 0x105261 0x1052bb := by
  point_left ⟨0x105261,4,.base 3 (.d8 56),64,0⟩, 56, 0x105265
  point_stack_store ⟨0x105265,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x10526a
  point_left ⟨0x10526a,4,.base 3 (.d8 48),64,0⟩, 48, 0x10526e
  point_stack_store ⟨0x10526e,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105273
  point_left ⟨0x105273,4,.base 3 (.d8 32),64,0⟩, 32, 0x105277
  point_left ⟨0x105277,4,.base 3 (.d8 40),64,1⟩, 40, 0x10527b
  point_stack_store ⟨0x10527b,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105280
  point_stack_store ⟨0x105280,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105285
  point_right ⟨0x105285,4,.base 14 (.d8 56),64,0⟩, 56, 0x105289
  point_stack_store ⟨0x105289,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x10528e
  point_right ⟨0x10528e,4,.base 14 (.d8 48),64,0⟩, 48, 0x105292
  point_stack_store ⟨0x105292,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105297
  point_right ⟨0x105297,4,.base 14 (.d8 32),64,0⟩, 32, 0x10529b
  point_right ⟨0x10529b,4,.base 14 (.d8 40),64,1⟩, 40, 0x10529f
  point_stack_store ⟨0x10529f,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x1052a4
  point_stack_store ⟨0x1052a4,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x1052a9
  point_register 0x1052b1
  point_register 0x1052b6
  point_register 0x1052bb
  exact .done

theorem segment_1052c0 : WorkSegment 20 0x1052c0 0x10531a := by
  point_left ⟨0x1052c0,4,.base 3 (.d8 88),64,0⟩, 88, 0x1052c4
  point_stack_store ⟨0x1052c4,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x1052c9
  point_left ⟨0x1052c9,4,.base 3 (.d8 80),64,0⟩, 80, 0x1052cd
  point_stack_store ⟨0x1052cd,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x1052d2
  point_left ⟨0x1052d2,4,.base 3 (.d8 64),64,0⟩, 64, 0x1052d6
  point_left ⟨0x1052d6,4,.base 3 (.d8 72),64,1⟩, 72, 0x1052da
  point_stack_store ⟨0x1052da,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x1052df
  point_stack_store ⟨0x1052df,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x1052e4
  point_right ⟨0x1052e4,4,.base 14 (.d8 88),64,0⟩, 88, 0x1052e8
  point_stack_store ⟨0x1052e8,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x1052ed
  point_right ⟨0x1052ed,4,.base 14 (.d8 80),64,0⟩, 80, 0x1052f1
  point_stack_store ⟨0x1052f1,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x1052f6
  point_right ⟨0x1052f6,4,.base 14 (.d8 64),64,0⟩, 64, 0x1052fa
  point_right ⟨0x1052fa,4,.base 14 (.d8 72),64,1⟩, 72, 0x1052fe
  point_stack_store ⟨0x1052fe,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105303
  point_stack_store ⟨0x105303,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105308
  point_register 0x10530d
  point_register 0x105312
  point_register 0x105317
  point_register 0x10531a
  exact .done

theorem segment_10531f : WorkSegment 20 0x10531f 0x10537b := by
  point_left ⟨0x10531f,4,.base 3 (.d8 24),64,0⟩, 24, 0x105323
  point_stack_store ⟨0x105323,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105328
  point_left ⟨0x105328,4,.base 3 (.d8 16),64,0⟩, 16, 0x10532c
  point_stack_store ⟨0x10532c,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105331
  point_left ⟨0x105331,3,.base 3 .none,64,0⟩, 0, 0x105334
  point_left ⟨0x105334,4,.base 3 (.d8 8),64,1⟩, 8, 0x105338
  point_stack_store ⟨0x105338,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x10533d
  point_stack_store ⟨0x10533d,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105342
  point_left ⟨0x105342,4,.base 3 (.d8 56),64,0⟩, 56, 0x105346
  point_stack_store ⟨0x105346,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x10534b
  point_left ⟨0x10534b,4,.base 3 (.d8 48),64,0⟩, 48, 0x10534f
  point_stack_store ⟨0x10534f,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105354
  point_left ⟨0x105354,4,.base 3 (.d8 32),64,0⟩, 32, 0x105358
  point_left ⟨0x105358,4,.base 3 (.d8 40),64,1⟩, 40, 0x10535c
  point_stack_store ⟨0x10535c,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105361
  point_stack_store ⟨0x105361,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105366
  point_register 0x10536e
  point_register 0x105373
  point_register 0x105378
  point_register 0x10537b
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
