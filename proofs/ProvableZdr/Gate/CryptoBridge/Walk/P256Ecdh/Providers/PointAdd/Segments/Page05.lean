import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Syntax

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem segment_10581b : WorkSegment 12 0x10581b 0x105862 := by
  point_stack_load ⟨0x10581b,8,.sib 4 none 0 (.d32 416),64,0⟩, 416, 0x105823
  point_stack_store ⟨0x105823,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105828
  point_stack_load ⟨0x105828,8,.sib 4 none 0 (.d32 408),64,0⟩, 408, 0x105830
  point_stack_store ⟨0x105830,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105835
  point_stack_load ⟨0x105835,8,.sib 4 none 0 (.d32 392),64,0⟩, 392, 0x10583d
  point_stack_load ⟨0x10583d,8,.sib 4 none 0 (.d32 400),64,1⟩, 400, 0x105845
  point_stack_store ⟨0x105845,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x10584a
  point_stack_store ⟨0x10584a,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x10584f
  point_register 0x105857
  point_register 0x10585c
  point_register 0x10585f
  point_register 0x105862
  exact .done

theorem segment_105867 : WorkSegment 19 0x105867 0x1058e1 := by
  point_stack_load ⟨0x105867,8,.sib 4 none 0 (.d32 192),64,0⟩, 192, 0x10586f
  point_stack_store ⟨0x10586f,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩, 64, 0x105874
  point_stack_load ⟨0x105874,8,.sib 4 none 0 (.d32 184),64,0⟩, 184, 0x10587c
  point_stack_store ⟨0x10587c,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩, 56, 0x105881
  point_stack_load ⟨0x105881,8,.sib 4 none 0 (.d32 168),64,0⟩, 168, 0x105889
  point_stack_load ⟨0x105889,8,.sib 4 none 0 (.d32 176),64,1⟩, 176, 0x105891
  point_stack_store ⟨0x105891,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩, 48, 0x105896
  point_stack_store ⟨0x105896,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩, 40, 0x10589b
  point_stack_load ⟨0x10589b,8,.sib 4 none 0 (.d32 448),64,0⟩, 448, 0x1058a3
  point_stack_store ⟨0x1058a3,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x1058a8
  point_stack_load ⟨0x1058a8,8,.sib 4 none 0 (.d32 440),64,0⟩, 440, 0x1058b0
  point_stack_store ⟨0x1058b0,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x1058b5
  point_stack_load ⟨0x1058b5,8,.sib 4 none 0 (.d32 424),64,0⟩, 424, 0x1058bd
  point_stack_load ⟨0x1058bd,8,.sib 4 none 0 (.d32 432),64,1⟩, 432, 0x1058c5
  point_stack_store ⟨0x1058c5,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x1058ca
  point_stack_store ⟨0x1058ca,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x1058cf
  point_register 0x1058d7
  point_register 0x1058dc
  point_register 0x1058e1
  exact .done

theorem segment_1058e6 : WorkSegment 3 0x1058e6 0x1058f9 := by
  point_register 0x1058ee
  point_register 0x1058f6
  point_register 0x1058f9
  exact .done

theorem segment_1058fe : WorkSegment 3 0x1058fe 0x105909 := by
  point_register 0x105903
  point_register 0x105906
  point_register 0x105909
  exact .done

theorem segment_10590e : WorkSegment 12 0x10590e 0x10594c := by
  point_stack_load ⟨0x10590e,8,.sib 4 none 0 (.d32 128),64,0⟩, 128, 0x105916
  point_stack_store ⟨0x105916,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x10591b
  point_stack_load ⟨0x10591b,5,.sib 4 none 0 (.d8 120),64,0⟩, 120, 0x105920
  point_stack_store ⟨0x105920,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x105925
  point_stack_load ⟨0x105925,5,.sib 4 none 0 (.d8 104),64,0⟩, 104, 0x10592a
  point_stack_load ⟨0x10592a,5,.sib 4 none 0 (.d8 112),64,1⟩, 112, 0x10592f
  point_stack_store ⟨0x10592f,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩, 16, 0x105934
  point_stack_store ⟨0x105934,5,.sib 4 none 0 (.d8 8),64,.move (.reg 0)⟩, 8, 0x105939
  point_register 0x105941
  point_register 0x105946
  point_register 0x105949
  point_register 0x10594c
  exact .done

theorem segment_105951 : WorkSegment 11 0x105951 0x10599b := by
  point_register 0x10595b
  point_stack_store ⟨0x10595b,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩, 32, 0x105960
  point_register 0x10596a
  point_stack_store ⟨0x10596a,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩, 24, 0x10596f
  point_register 0x105979
  point_stack_store ⟨0x105979,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩, 16, 0x10597e
  point_stack_store ⟨0x10597e,5,.sib 4 none 0 (.d8 8),64,.move (.reg 12)⟩, 8, 0x105983
  point_register 0x10598b
  point_register 0x105990
  point_register 0x105993
  point_register 0x10599b
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
