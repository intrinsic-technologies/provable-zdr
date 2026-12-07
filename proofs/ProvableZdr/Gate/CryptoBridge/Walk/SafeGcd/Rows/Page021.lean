-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row11193a : ScalarRow table 0x11193a (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11193a 13) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11193a 13)

theorem row11193d : ScalarRow table 0x11193d (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11193d 13 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11193d 13 8)

theorem row111940 : ScalarRow table 0x111940 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111940 13 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111940 13 0)

theorem row111943 : ScalarRow table 0x111943 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111943 2 0 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111943 2 0 1)

theorem row111945 : ScalarRow table 0x111945 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111945 10 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111945 10 13)

theorem row111948 : ScalarRow table 0x111948 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111948 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111948 2 1 0)

theorem row11194a : ScalarRow table 0x11194a (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x11194a 3 10) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x11194a 3 10)

theorem row11194d : ScalarRow table 0x11194d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x48)) (0x11194d + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x11194d 6 (.sib 4 none 0 (.d8 0x48))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11194d 6 (.sib 4 none 0 (.d8 0x48))) (.operand (.sib 4 none 0 (.d8 0x48)) (0x11194d + BitVec.ofNat 64 5))

theorem row111952 : ScalarRow table 0x111952 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111952 3 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111952 3 6)

theorem row111955 : ScalarRow table 0x111955 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111955 2) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111955 2)

theorem row111958 : ScalarRow table 0x111958 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111958 11 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111958 11 7)

theorem row11195b : ScalarRow table 0x11195b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x44)) (0x11195b + BitVec.ofNat 64 4)) 4) .none .none (movR32M32LowEffect 0x11195b 5 (.sib 4 none 0 (.d8 0x44))) := by
  safe_movR32M32Low_read4_none_none (movR32M32LowEffect 0x11195b 5 (.sib 4 none 0 (.d8 0x44))) (.operand (.sib 4 none 0 (.d8 0x44)) (0x11195b + BitVec.ofNat 64 4))

theorem row11195f : ScalarRow table 0x11195f (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11195f 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11195f 2 1 5)

theorem row111961 : ScalarRow table 0x111961 (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x111961 3 11) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x111961 3 11)

theorem row111964 : ScalarRow table 0x111964 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111964 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111964 2 1 0)

theorem row111966 : ScalarRow table 0x111966 (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x111966 3 7) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x111966 3 7)

theorem row111969 : ScalarRow table 0x111969 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111969 12 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111969 12 14)

theorem row11196c : ScalarRow table 0x11196c (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11196c 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11196c 2 1 5)

theorem row11196e : ScalarRow table 0x11196e (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x11196e 3 12) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x11196e 3 12)

theorem row111971 : ScalarRow table 0x111971 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111971 2 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111971 2 3)

theorem row111974 : ScalarRow table 0x111974 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111974 2 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111974 2 6)

theorem row111977 : ScalarRow table 0x111977 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111977 12 7) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111977 12 7)

theorem row11197a : ScalarRow table 0x11197a (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11197a 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11197a 2 1 0)

theorem row11197c : ScalarRow table 0x11197c (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x11197c 3 14) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x11197c 3 14)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
