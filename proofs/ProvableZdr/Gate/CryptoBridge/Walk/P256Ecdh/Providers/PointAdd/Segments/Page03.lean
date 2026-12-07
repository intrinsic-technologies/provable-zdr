import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_1055d3 : WorkSegment 3 0x1055d3 0x1055e1 := by
  point_register 0x1055db
  point_register 0x1055de
  point_register 0x1055e1
  exact .done

theorem segment_1055e6 : WorkSegment 20 0x1055e6 0x105642 := by
  point_left ⟨0x1055e6,4,.base 3 (.d8 24),64,0⟩, 24, 0x1055ea
  point_stack_store ⟨0x1055ea,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x1055ef
  point_left ⟨0x1055ef,4,.base 3 (.d8 16),64,0⟩, 16, 0x1055f3
  point_stack_store ⟨0x1055f3,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x1055f8
  point_left ⟨0x1055f8,3,.base 3 .none,64,0⟩, 0, 0x1055fb
  point_left ⟨0x1055fb,4,.base 3 (.d8 8),64,1⟩, 8, 0x1055ff
  point_stack_store ⟨0x1055ff,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105604
  point_stack_store ⟨0x105604,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105609
  point_left ⟨0x105609,4,.base 3 (.d8 88),64,0⟩, 88, 0x10560d
  point_stack_store ⟨0x10560d,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105612
  point_left ⟨0x105612,4,.base 3 (.d8 80),64,0⟩, 80, 0x105616
  point_stack_store ⟨0x105616,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x10561b
  point_left ⟨0x10561b,4,.base 3 (.d8 64),64,0⟩, 64, 0x10561f
  point_left ⟨0x10561f,4,.base 3 (.d8 72),64,1⟩, 72, 0x105623
  point_stack_store ⟨0x105623,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105628
  point_stack_store ⟨0x105628,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x10562d
  point_register 0x105635
  point_register 0x10563a
  point_register 0x10563f
  point_register 0x105642
  exact .done

theorem segment_105647 : WorkSegment 20 0x105647 0x1056a3 := by
  point_right ⟨0x105647,4,.base 14 (.d8 24),64,0⟩, 24, 0x10564b
  point_stack_store ⟨0x10564b,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105650
  point_right ⟨0x105650,4,.base 14 (.d8 16),64,0⟩, 16, 0x105654
  point_stack_store ⟨0x105654,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105659
  point_right ⟨0x105659,3,.base 14 .none,64,0⟩, 0, 0x10565c
  point_right ⟨0x10565c,4,.base 14 (.d8 8),64,1⟩, 8, 0x105660
  point_stack_store ⟨0x105660,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105665
  point_stack_store ⟨0x105665,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x10566a
  point_right ⟨0x10566a,4,.base 14 (.d8 88),64,0⟩, 88, 0x10566e
  point_stack_store ⟨0x10566e,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105673
  point_right ⟨0x105673,4,.base 14 (.d8 80),64,0⟩, 80, 0x105677
  point_stack_store ⟨0x105677,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x10567c
  point_right ⟨0x10567c,4,.base 14 (.d8 64),64,0⟩, 64, 0x105680
  point_right ⟨0x105680,4,.base 14 (.d8 72),64,1⟩, 72, 0x105684
  point_stack_store ⟨0x105684,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105689
  point_stack_store ⟨0x105689,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x10568e
  point_register 0x105696
  point_register 0x10569b
  point_register 0x1056a0
  point_register 0x1056a3
  exact .done

theorem segment_1056a8 : WorkSegment 4 0x1056a8 0x1056b9 := by
  point_register 0x1056b0
  point_register 0x1056b3
  point_register 0x1056b6
  point_register 0x1056b9
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
