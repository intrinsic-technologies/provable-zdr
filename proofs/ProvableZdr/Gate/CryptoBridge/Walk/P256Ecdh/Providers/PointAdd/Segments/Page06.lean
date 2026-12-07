import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_1059a0 : WorkSegment 20 0x1059a0 0x105a11 := by
  point_stack_load ⟨0x1059a0,5,.sib 4 none 0 (.d8 96),64,0⟩, 96, 0x1059a5
  point_stack_store ⟨0x1059a5,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x1059aa
  point_stack_load ⟨0x1059aa,5,.sib 4 none 0 (.d8 88),64,0⟩, 88, 0x1059af
  point_stack_store ⟨0x1059af,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x1059b4
  point_stack_load ⟨0x1059b4,5,.sib 4 none 0 (.d8 72),64,0⟩, 72, 0x1059b9
  point_stack_load ⟨0x1059b9,5,.sib 4 none 0 (.d8 80),64,1⟩, 80, 0x1059be
  point_stack_store ⟨0x1059be,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x1059c3
  point_stack_store ⟨0x1059c3,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x1059c8
  point_stack_load ⟨0x1059c8,8,.sib 4 none 0 (.d32 480),64,0⟩, 480, 0x1059d0
  point_stack_store ⟨0x1059d0,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x1059d5
  point_stack_load ⟨0x1059d5,8,.sib 4 none 0 (.d32 472),64,0⟩, 472, 0x1059dd
  point_stack_store ⟨0x1059dd,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x1059e2
  point_stack_load ⟨0x1059e2,8,.sib 4 none 0 (.d32 456),64,0⟩, 456, 0x1059ea
  point_stack_load ⟨0x1059ea,8,.sib 4 none 0 (.d32 464),64,1⟩, 464, 0x1059f2
  point_stack_store ⟨0x1059f2,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x1059f7
  point_stack_store ⟨0x1059f7,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x1059fc
  point_register 0x105a04
  point_register 0x105a09
  point_register 0x105a0e
  point_register 0x105a11
  exact .done

theorem segment_105a16 : WorkSegment 4 0x105a16 0x105a27 := by
  point_register 0x105a1e
  point_register 0x105a21
  point_register 0x105a24
  point_register 0x105a27
  exact .done

theorem segment_105a2c : WorkSegment 3 0x105a2c 0x105a37 := by
  point_register 0x105a31
  point_register 0x105a34
  point_register 0x105a37
  exact .done

theorem segment_105a3c : WorkSegment 12 0x105a3c 0x105a83 := by
  point_stack_load ⟨0x105a3c,8,.sib 4 none 0 (.d32 512),64,0⟩, 512, 0x105a44
  point_stack_store ⟨0x105a44,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105a49
  point_stack_load ⟨0x105a49,8,.sib 4 none 0 (.d32 504),64,0⟩, 504, 0x105a51
  point_stack_store ⟨0x105a51,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105a56
  point_stack_load ⟨0x105a56,8,.sib 4 none 0 (.d32 488),64,0⟩, 488, 0x105a5e
  point_stack_load ⟨0x105a5e,8,.sib 4 none 0 (.d32 496),64,1⟩, 496, 0x105a66
  point_stack_store ⟨0x105a66,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105a6b
  point_stack_store ⟨0x105a6b,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105a70
  point_register 0x105a78
  point_register 0x105a7d
  point_register 0x105a80
  point_register 0x105a83
  exact .done

theorem segment_105a88 : WorkSegment 3 0x105a88 0x105a95 := by
  point_register 0x105a8d
  point_register 0x105a90
  point_register 0x105a95
  exact .done

theorem segment_105a9a : WorkSegment 12 0x105a9a 0x105ad5 := by
  point_stack_load ⟨0x105a9a,5,.sib 4 none 0 (.d8 96),64,0⟩, 96, 0x105a9f
  point_stack_store ⟨0x105a9f,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105aa4
  point_stack_load ⟨0x105aa4,5,.sib 4 none 0 (.d8 88),64,0⟩, 88, 0x105aa9
  point_stack_store ⟨0x105aa9,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105aae
  point_stack_load ⟨0x105aae,5,.sib 4 none 0 (.d8 72),64,0⟩, 72, 0x105ab3
  point_stack_load ⟨0x105ab3,5,.sib 4 none 0 (.d8 80),64,1⟩, 80, 0x105ab8
  point_stack_store ⟨0x105ab8,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105abd
  point_stack_store ⟨0x105abd,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105ac2
  point_register 0x105aca
  point_register 0x105acf
  point_register 0x105ad2
  point_register 0x105ad5
  exact .done

theorem segment_105ada : WorkSegment 4 0x105ada 0x105aeb := by
  point_register 0x105ae2
  point_register 0x105ae5
  point_register 0x105ae8
  point_register 0x105aeb
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
