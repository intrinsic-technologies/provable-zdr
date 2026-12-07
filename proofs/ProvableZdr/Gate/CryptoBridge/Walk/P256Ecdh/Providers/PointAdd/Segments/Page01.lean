import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_105380 : WorkSegment 20 0x105380 0x1053dc := by
  point_right ⟨0x105380,4,.base 14 (.d8 24),64,0⟩, 24, 0x105384
  point_stack_store ⟨0x105384,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105389
  point_right ⟨0x105389,4,.base 14 (.d8 16),64,0⟩, 16, 0x10538d
  point_stack_store ⟨0x10538d,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105392
  point_right ⟨0x105392,3,.base 14 .none,64,0⟩, 0, 0x105395
  point_right ⟨0x105395,4,.base 14 (.d8 8),64,1⟩, 8, 0x105399
  point_stack_store ⟨0x105399,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x10539e
  point_stack_store ⟨0x10539e,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x1053a3
  point_right ⟨0x1053a3,4,.base 14 (.d8 56),64,0⟩, 56, 0x1053a7
  point_stack_store ⟨0x1053a7,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x1053ac
  point_right ⟨0x1053ac,4,.base 14 (.d8 48),64,0⟩, 48, 0x1053b0
  point_stack_store ⟨0x1053b0,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x1053b5
  point_right ⟨0x1053b5,4,.base 14 (.d8 32),64,0⟩, 32, 0x1053b9
  point_right ⟨0x1053b9,4,.base 14 (.d8 40),64,1⟩, 40, 0x1053bd
  point_stack_store ⟨0x1053bd,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x1053c2
  point_stack_store ⟨0x1053c2,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x1053c7
  point_register 0x1053cf
  point_register 0x1053d4
  point_register 0x1053d9
  point_register 0x1053dc
  exact .done

theorem segment_1053e1 : WorkSegment 4 0x1053e1 0x1053f2 := by
  point_register 0x1053e9
  point_register 0x1053ec
  point_register 0x1053ef
  point_register 0x1053f2
  exact .done

theorem segment_1053f7 : WorkSegment 20 0x1053f7 0x105468 := by
  point_stack_load ⟨0x1053f7,5,.sib 4 none 0 (.d8 96),64,0⟩, 96, 0x1053fc
  point_stack_store ⟨0x1053fc,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105401
  point_stack_load ⟨0x105401,5,.sib 4 none 0 (.d8 88),64,0⟩, 88, 0x105406
  point_stack_store ⟨0x105406,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x10540b
  point_stack_load ⟨0x10540b,5,.sib 4 none 0 (.d8 72),64,0⟩, 72, 0x105410
  point_stack_load ⟨0x105410,5,.sib 4 none 0 (.d8 80),64,1⟩, 80, 0x105415
  point_stack_store ⟨0x105415,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x10541a
  point_stack_store ⟨0x10541a,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x10541f
  point_stack_load ⟨0x10541f,8,.sib 4 none 0 (.d32 192),64,0⟩, 192, 0x105427
  point_stack_store ⟨0x105427,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x10542c
  point_stack_load ⟨0x10542c,8,.sib 4 none 0 (.d32 184),64,0⟩, 184, 0x105434
  point_stack_store ⟨0x105434,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105439
  point_stack_load ⟨0x105439,8,.sib 4 none 0 (.d32 168),64,0⟩, 168, 0x105441
  point_stack_load ⟨0x105441,8,.sib 4 none 0 (.d32 176),64,1⟩, 176, 0x105449
  point_stack_store ⟨0x105449,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x10544e
  point_stack_store ⟨0x10544e,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105453
  point_register 0x10545b
  point_register 0x105460
  point_register 0x105465
  point_register 0x105468
  exact .done

theorem segment_10546d : WorkSegment 3 0x10546d 0x10547b := by
  point_register 0x105475
  point_register 0x105478
  point_register 0x10547b
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
