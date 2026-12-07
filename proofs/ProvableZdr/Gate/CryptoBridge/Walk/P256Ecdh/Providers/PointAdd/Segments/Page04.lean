import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_1056be : WorkSegment 20 0x1056be 0x105726 := by
  point_stack_load ⟨0x1056be,5,.sib 4 none 0 (.d8 96),64,0⟩, 96, 0x1056c3
  point_stack_store ⟨0x1056c3,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x1056c8
  point_stack_load ⟨0x1056c8,5,.sib 4 none 0 (.d8 88),64,0⟩, 88, 0x1056cd
  point_stack_store ⟨0x1056cd,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x1056d2
  point_stack_load ⟨0x1056d2,5,.sib 4 none 0 (.d8 72),64,0⟩, 72, 0x1056d7
  point_stack_load ⟨0x1056d7,5,.sib 4 none 0 (.d8 80),64,1⟩, 80, 0x1056dc
  point_stack_store ⟨0x1056dc,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x1056e1
  point_stack_store ⟨0x1056e1,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x1056e6
  point_stack_load ⟨0x1056e6,8,.sib 4 none 0 (.d32 128),64,0⟩, 128, 0x1056ee
  point_stack_store ⟨0x1056ee,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x1056f3
  point_stack_load ⟨0x1056f3,5,.sib 4 none 0 (.d8 120),64,0⟩, 120, 0x1056f8
  point_stack_store ⟨0x1056f8,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x1056fd
  point_stack_load ⟨0x1056fd,5,.sib 4 none 0 (.d8 104),64,0⟩, 104, 0x105702
  point_stack_load ⟨0x105702,5,.sib 4 none 0 (.d8 112),64,1⟩, 112, 0x105707
  point_stack_store ⟨0x105707,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x10570c
  point_stack_store ⟨0x10570c,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105711
  point_register 0x105719
  point_register 0x10571e
  point_register 0x105723
  point_register 0x105726
  exact .done

theorem segment_10572b : WorkSegment 3 0x10572b 0x105739 := by
  point_register 0x105733
  point_register 0x105736
  point_register 0x105739
  exact .done

theorem segment_10573e : WorkSegment 20 0x10573e 0x1057ba := by
  point_stack_load ⟨0x10573e,8,.sib 4 none 0 (.d32 128),64,0⟩, 128, 0x105746
  point_stack_store ⟨0x105746,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x10574b
  point_stack_load ⟨0x10574b,5,.sib 4 none 0 (.d8 120),64,0⟩, 120, 0x105750
  point_stack_store ⟨0x105750,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105755
  point_stack_load ⟨0x105755,5,.sib 4 none 0 (.d8 104),64,0⟩, 104, 0x10575a
  point_stack_load ⟨0x10575a,5,.sib 4 none 0 (.d8 112),64,1⟩, 112, 0x10575f
  point_stack_store ⟨0x10575f,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105764
  point_stack_store ⟨0x105764,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105769
  point_register 0x105773
  point_stack_store ⟨0x105773,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105778
  point_register 0x105782
  point_stack_store ⟨0x105782,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105787
  point_register 0x105791
  point_stack_store ⟨0x105791,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩, 16, 0x105796
  point_register 0x1057a0
  point_stack_store ⟨0x1057a0,5,.sib 4 none 0 (.d8 8),64,.move (.reg 12)⟩, 8, 0x1057a5
  point_register 0x1057ad
  point_register 0x1057b2
  point_register 0x1057b7
  point_register 0x1057ba
  exact .done

theorem segment_1057bf : WorkSegment 12 0x1057bf 0x105806 := by
  point_stack_load ⟨0x1057bf,8,.sib 4 none 0 (.d32 320),64,0⟩, 320, 0x1057c7
  point_stack_store ⟨0x1057c7,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x1057cc
  point_stack_load ⟨0x1057cc,8,.sib 4 none 0 (.d32 312),64,0⟩, 312, 0x1057d4
  point_stack_store ⟨0x1057d4,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x1057d9
  point_stack_load ⟨0x1057d9,8,.sib 4 none 0 (.d32 296),64,0⟩, 296, 0x1057e1
  point_stack_load ⟨0x1057e1,8,.sib 4 none 0 (.d32 304),64,1⟩, 304, 0x1057e9
  point_stack_store ⟨0x1057e9,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x1057ee
  point_stack_store ⟨0x1057ee,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x1057f3
  point_register 0x1057fb
  point_register 0x105800
  point_register 0x105803
  point_register 0x105806
  exact .done

theorem segment_10580b : WorkSegment 3 0x10580b 0x105816 := by
  point_register 0x105810
  point_register 0x105813
  point_register 0x105816
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
