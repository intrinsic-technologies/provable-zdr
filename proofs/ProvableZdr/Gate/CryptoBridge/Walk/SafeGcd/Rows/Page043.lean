-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row112753 : ScalarRow table 0x112753 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112753 3 13) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112753 3 13)

theorem row112756 : ScalarRow table 0x112756 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x112756 15) := by
  safe_notR64_plain0_none_none (notR64Effect 0x112756 15)

theorem row112759 : ScalarRow table 0x112759 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112759 13 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112759 13 8)

theorem row11275c : ScalarRow table 0x11275c (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11275c 13 15) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11275c 13 15)

theorem row11275f : ScalarRow table 0x11275f (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11275f 15 8) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11275f 15 8)

theorem row112762 : ScalarRow table 0x112762 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112762 15 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112762 15 3)

theorem row112765 : ScalarRow table 0x112765 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x112765 15 13) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x112765 15 13)

theorem row112768 : ScalarRow table 0x112768 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x112768 4 15 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x112768 4 15 63)

theorem row11276c : ScalarRow table 0x11276c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x11276c + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x11276c 15 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11276c 15 (.sib 4 none 0 (.d8 0x8)))

theorem row112771 : ScalarRow table 0x112771 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112771 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x112771 13 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112771 13 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112771 + BitVec.ofNat 64 5))

theorem row112776 : ScalarRow table 0x112776 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x112776 3 15 15) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x112776 3 15 15)

theorem row112779 : ScalarRow table 0x112779 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x112779 15 13) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x112779 15 13)

theorem row11277c : ScalarRow table 0x11277c (Window.mk .read (.operand (.base 1 (.d8 0x18)) (0x11277c + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x11277c 1 (.base 1 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11277c 1 (.base 1 (.d8 0x18))) (.operand (.base 1 (.d8 0x18)) (0x11277c + BitVec.ofNat 64 4))

theorem row112780 : ScalarRow table 0x112780 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112780 13 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112780 13 1)

theorem row112783 : ScalarRow table 0x112783 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x112783 13 0) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x112783 13 0)

theorem row112786 : ScalarRow table 0x112786 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x112786 4 15 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x112786 4 15 63)

theorem row11278a : ScalarRow table 0x11278a (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x11278a 15 13) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x11278a 15 13)

theorem row11278d : ScalarRow table 0x11278d (Window.mk .plain .stack 0) .none .none (notR64Effect 0x11278d 1) := by
  safe_notR64_plain0_none_none (notR64Effect 0x11278d 1)

theorem row112790 : ScalarRow table 0x112790 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112790 13 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112790 13 0)

theorem row112793 : ScalarRow table 0x112793 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112793 13 1) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112793 13 1)

theorem row112796 : ScalarRow table 0x112796 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x112796 1 0) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x112796 1 0)

theorem row112799 : ScalarRow table 0x112799 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112799 1 15) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112799 1 15)

theorem row11279c : ScalarRow table 0x11279c (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11279c 1 13) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11279c 1 13)

theorem row11279f : ScalarRow table 0x11279f (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x11279f 4 1 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x11279f 4 1 63)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
