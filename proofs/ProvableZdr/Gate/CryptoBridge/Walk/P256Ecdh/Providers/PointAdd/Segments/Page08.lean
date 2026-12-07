import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_105c78 : WorkSegment 12 0x105c78 0x105cbc := by
  point_stack_load ⟨0x105c78,8,.sib 4 none 0 (.d32 224),64,0⟩, 224, 0x105c80
  point_stack_store ⟨0x105c80,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105c85
  point_stack_load ⟨0x105c85,8,.sib 4 none 0 (.d32 216),64,0⟩, 216, 0x105c8d
  point_stack_store ⟨0x105c8d,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105c92
  point_stack_load ⟨0x105c92,8,.sib 4 none 0 (.d32 200),64,0⟩, 200, 0x105c9a
  point_stack_load ⟨0x105c9a,8,.sib 4 none 0 (.d32 208),64,1⟩, 208, 0x105ca2
  point_stack_store ⟨0x105ca2,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105ca7
  point_stack_store ⟨0x105ca7,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105cac
  point_register 0x105cb1
  point_register 0x105cb6
  point_register 0x105cb9
  point_register 0x105cbc
  exact .done

theorem segment_105cc1 : WorkSegment 3 0x105cc1 0x105ccc := by
  point_register 0x105cc6
  point_register 0x105cc9
  point_register 0x105ccc
  exact .done

theorem segment_105cd1 : WorkSegment 12 0x105cd1 0x105d0d := by
  point_stack_load ⟨0x105cd1,5,.sib 4 none 0 (.d8 32),64,0⟩, 32, 0x105cd6
  point_output ⟨0x105cd6,4,.base 3 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105cda
  point_stack_load ⟨0x105cda,5,.sib 4 none 0 (.d8 24),64,0⟩, 24, 0x105cdf
  point_output ⟨0x105cdf,4,.base 3 (.d8 48),64,.move (.reg 0)⟩, 48, 0x105ce3
  point_stack_load ⟨0x105ce3,5,.sib 4 none 0 (.d8 8),64,0⟩, 8, 0x105ce8
  point_stack_load ⟨0x105ce8,5,.sib 4 none 0 (.d8 16),64,1⟩, 16, 0x105ced
  point_output ⟨0x105ced,4,.base 3 (.d8 40),64,.move (.reg 1)⟩, 40, 0x105cf1
  point_output ⟨0x105cf1,4,.base 3 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105cf5
  point_register 0x105cfa
  point_register 0x105cfd
  point_register 0x105d05
  point_register 0x105d0d
  exact .done

theorem segment_105d12 : WorkSegment 4 0x105d12 0x105d25 := by
  point_register 0x105d17
  point_register 0x105d1a
  point_register 0x105d22
  point_register 0x105d25
  exact .done

theorem segment_105d2a : WorkSegment 3 0x105d2a 0x105d38 := by
  point_register 0x105d32
  point_register 0x105d35
  point_register 0x105d38
  exact .done

theorem segment_105d3d : WorkSegment 8 0x105d3d 0x105d6d := by
  point_stack_load ⟨0x105d3d,8,.sib 4 none 0 (.d32 160),64,0⟩, 160, 0x105d45
  point_output ⟨0x105d45,4,.base 3 (.d8 88),64,.move (.reg 0)⟩, 88, 0x105d49
  point_stack_load ⟨0x105d49,8,.sib 4 none 0 (.d32 152),64,0⟩, 152, 0x105d51
  point_output ⟨0x105d51,4,.base 3 (.d8 80),64,.move (.reg 0)⟩, 80, 0x105d55
  point_stack_load ⟨0x105d55,8,.sib 4 none 0 (.d32 136),64,0⟩, 136, 0x105d5d
  point_stack_load ⟨0x105d5d,8,.sib 4 none 0 (.d32 144),64,1⟩, 144, 0x105d65
  point_output ⟨0x105d65,4,.base 3 (.d8 72),64,.move (.reg 1)⟩, 72, 0x105d69
  point_output ⟨0x105d69,4,.base 3 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105d6d
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
