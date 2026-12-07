-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111821 : ScalarRow table 0x111821 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x111821 7) := by
  safe_notR64_plain0_none_none (notR64Effect 0x111821 7)

theorem row111824 : ScalarRow table 0x111824 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111824 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111824 8 0)

theorem row111827 : ScalarRow table 0x111827 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111827 8 7) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111827 8 7)

theorem row11182a : ScalarRow table 0x11182a (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11182a 7 0) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11182a 7 0)

theorem row11182d : ScalarRow table 0x11182d (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11182d 3 10 10) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11182d 3 10 10)

theorem row111830 : ScalarRow table 0x111830 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111830 7 13) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111830 7 13)

theorem row111833 : ScalarRow table 0x111833 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111833 7 8) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111833 7 8)

theorem row111836 : ScalarRow table 0x111836 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111836 4 7 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111836 4 7 63)

theorem row11183a : ScalarRow table 0x11183a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x11183a + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x11183a 7 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11183a 7 (.sib 4 none 0 (.d8 0x10)))

theorem row11183f : ScalarRow table 0x11183f (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11183f 2 0 0) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11183f 2 0 0)

theorem row111841 : ScalarRow table 0x111841 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111841 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x111841 0 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x111841 0 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111841 + BitVec.ofNat 64 5))

theorem row111846 : ScalarRow table 0x111846 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111846 6 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111846 6 14)

theorem row111849 : ScalarRow table 0x111849 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111849 6 2) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111849 6 2)

theorem row11184c : ScalarRow table 0x11184c (Window.mk .plain .stack 0) .none .none (notR64Effect 0x11184c 14) := by
  safe_notR64_plain0_none_none (notR64Effect 0x11184c 14)

theorem row11184f : ScalarRow table 0x11184f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11184f 7 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11184f 7 2)

theorem row111852 : ScalarRow table 0x111852 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111852 7 14) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111852 7 14)

theorem row111855 : ScalarRow table 0x111855 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111855 14 2) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111855 14 2)

theorem row111858 : ScalarRow table 0x111858 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x111858 4 0 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x111858 4 0 63)

theorem row11185c : ScalarRow table 0x11185c (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x11185c 0 6) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x11185c 0 6)

theorem row11185f : ScalarRow table 0x11185f (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11185f 14 0) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11185f 14 0)

theorem row111862 : ScalarRow table 0x111862 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111862 14 7) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111862 14 7)

theorem row111865 : ScalarRow table 0x111865 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111865 4 14 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111865 4 14 63)

theorem row111869 : ScalarRow table 0x111869 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111869 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111869 14 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111869 14 (.sib 4 none 0 (.d8 0x10)))

theorem row11186e : ScalarRow table 0x11186e (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x11186e 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x11186e 2 (.sib 4 none 0 (.d8 0x10)))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
