import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_105af0 : WorkSegment 20 0x105af0 0x105b6d := by
  point_stack_load ⟨0x105af0,8,.sib 4 none 0 (.d32 384),64,0⟩, 384, 0x105af8
  point_stack_store ⟨0x105af8,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105afd
  point_stack_load ⟨0x105afd,8,.sib 4 none 0 (.d32 376),64,0⟩, 376, 0x105b05
  point_stack_store ⟨0x105b05,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105b0a
  point_stack_load ⟨0x105b0a,8,.sib 4 none 0 (.d32 360),64,0⟩, 360, 0x105b12
  point_stack_load ⟨0x105b12,8,.sib 4 none 0 (.d32 368),64,1⟩, 368, 0x105b1a
  point_stack_store ⟨0x105b1a,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105b1f
  point_stack_store ⟨0x105b1f,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105b24
  point_stack_load ⟨0x105b24,8,.sib 4 none 0 (.d32 256),64,0⟩, 256, 0x105b2c
  point_stack_store ⟨0x105b2c,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105b31
  point_stack_load ⟨0x105b31,8,.sib 4 none 0 (.d32 248),64,0⟩, 248, 0x105b39
  point_stack_store ⟨0x105b39,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105b3e
  point_stack_load ⟨0x105b3e,8,.sib 4 none 0 (.d32 232),64,0⟩, 232, 0x105b46
  point_stack_load ⟨0x105b46,8,.sib 4 none 0 (.d32 240),64,1⟩, 240, 0x105b4e
  point_stack_store ⟨0x105b4e,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105b53
  point_stack_store ⟨0x105b53,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105b58
  point_register 0x105b60
  point_register 0x105b65
  point_register 0x105b6a
  point_register 0x105b6d
  exact .done

theorem segment_105b72 : WorkSegment 20 0x105b72 0x105bef := by
  point_stack_load ⟨0x105b72,8,.sib 4 none 0 (.d32 288),64,0⟩, 288, 0x105b7a
  point_stack_store ⟨0x105b7a,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105b7f
  point_stack_load ⟨0x105b7f,8,.sib 4 none 0 (.d32 280),64,0⟩, 280, 0x105b87
  point_stack_store ⟨0x105b87,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105b8c
  point_stack_load ⟨0x105b8c,8,.sib 4 none 0 (.d32 264),64,0⟩, 264, 0x105b94
  point_stack_load ⟨0x105b94,8,.sib 4 none 0 (.d32 272),64,1⟩, 272, 0x105b9c
  point_stack_store ⟨0x105b9c,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105ba1
  point_stack_store ⟨0x105ba1,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x105ba6
  point_stack_load ⟨0x105ba6,8,.sib 4 none 0 (.d32 544),64,0⟩, 544, 0x105bae
  point_stack_store ⟨0x105bae,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105bb3
  point_stack_load ⟨0x105bb3,8,.sib 4 none 0 (.d32 536),64,0⟩, 536, 0x105bbb
  point_stack_store ⟨0x105bbb,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105bc0
  point_stack_load ⟨0x105bc0,8,.sib 4 none 0 (.d32 520),64,0⟩, 520, 0x105bc8
  point_stack_load ⟨0x105bc8,8,.sib 4 none 0 (.d32 528),64,1⟩, 528, 0x105bd0
  point_stack_store ⟨0x105bd0,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105bd5
  point_stack_store ⟨0x105bd5,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105bda
  point_register 0x105be2
  point_register 0x105be7
  point_register 0x105bec
  point_register 0x105bef
  exact .done

theorem segment_105bf4 : WorkSegment 3 0x105bf4 0x105bff := by
  point_register 0x105bf9
  point_register 0x105bfc
  point_register 0x105bff
  exact .done

theorem segment_105c04 : WorkSegment 20 0x105c04 0x105c73 := by
  point_stack_load ⟨0x105c04,5,.sib 4 none 0 (.d8 32),64,0⟩, 32, 0x105c09
  point_output ⟨0x105c09,4,.base 3 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105c0d
  point_stack_load ⟨0x105c0d,5,.sib 4 none 0 (.d8 24),64,0⟩, 24, 0x105c12
  point_output ⟨0x105c12,4,.base 3 (.d8 16),64,.move (.reg 0)⟩, 16, 0x105c16
  point_stack_load ⟨0x105c16,5,.sib 4 none 0 (.d8 8),64,0⟩, 8, 0x105c1b
  point_stack_load ⟨0x105c1b,5,.sib 4 none 0 (.d8 16),64,1⟩, 16, 0x105c20
  point_output ⟨0x105c20,4,.base 3 (.d8 8),64,.move (.reg 1)⟩, 8, 0x105c24
  point_output ⟨0x105c24,3,.base 3 .none,64,.move (.reg 0)⟩, 0, 0x105c27
  point_stack_load ⟨0x105c27,8,.sib 4 none 0 (.d32 352),64,0⟩, 352, 0x105c2f
  point_stack_store ⟨0x105c2f,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105c34
  point_stack_load ⟨0x105c34,8,.sib 4 none 0 (.d32 344),64,0⟩, 344, 0x105c3c
  point_stack_store ⟨0x105c3c,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105c41
  point_stack_load ⟨0x105c41,8,.sib 4 none 0 (.d32 328),64,0⟩, 328, 0x105c49
  point_stack_load ⟨0x105c49,8,.sib 4 none 0 (.d32 336),64,1⟩, 336, 0x105c51
  point_stack_store ⟨0x105c51,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105c56
  point_stack_store ⟨0x105c56,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105c5b
  point_register 0x105c63
  point_register 0x105c68
  point_register 0x105c6b
  point_register 0x105c73
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
