-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1118e2 : ScalarRow table 0x1118e2 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 5) (setccR8Effect 0x1118e2 4 9)) := by
  safe_setccR8_plain0_zero_none (atFlags (condHolds 5) (setccR8Effect 0x1118e2 4 9))

theorem row1118e6 : ScalarRow table 0x1118e6 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x44)) (0x1118e6 + BitVec.ofNat 64 5)) 4) .none .carry (cmpMImm8Effect 0x1118e6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x40) := by
  safe_cmpMImm8_read4_none_carry (cmpMImm8Effect 0x1118e6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x40) (.operand (.sib 4 none 0 (.d8 0x44)) (0x1118e6 + BitVec.ofNat 64 5))

theorem row1118eb : ScalarRow table 0x1118eb (Window.mk .plain .stack 0) .carry .none (jccEffect 0x1118eb 6 3 ((0x248 : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_carry_none (jccEffect 0x1118eb 6 3 ((0x248 : BitVec 32).signExtend 64))

theorem row1118f1 : ScalarRow table 0x1118f1 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xe)) (0x1118f1 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1118f1 5 9 (.sib 4 none 0 (.d8 0xe))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1118f1 5 9 (.sib 4 none 0 (.d8 0xe)))

theorem row1118f6 : ScalarRow table 0x1118f6 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x44)) (0x1118f6 + BitVec.ofNat 64 5)) 4) .none .zero (cmpMImm8Effect 0x1118f6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x0) := by
  safe_cmpMImm8_read4_none_zero (cmpMImm8Effect 0x1118f6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x0) (.operand (.sib 4 none 0 (.d8 0x44)) (0x1118f6 + BitVec.ofNat 64 5))

theorem row1118fb : ScalarRow table 0x1118fb (Window.mk .plain .stack 0) .zero .none (jccEffect 0x1118fb 6 4 ((0x250 : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_zero_none (jccEffect 0x1118fb 6 4 ((0x250 : BitVec 32).signExtend 64))

theorem row111901 : ScalarRow table 0x111901 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111901 10 13) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111901 10 13)

theorem row111904 : ScalarRow table 0x111904 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111904 7) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111904 7)

theorem row111907 : ScalarRow table 0x111907 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111907 7 10) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111907 7 10)

theorem row11190a : ScalarRow table 0x11190a (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11190a 7 13) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11190a 7 13)

theorem row11190d : ScalarRow table 0x11190d (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11190d 5 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11190d 5 11)

theorem row111910 : ScalarRow table 0x111910 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111910 14) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111910 14)

theorem row111913 : ScalarRow table 0x111913 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111913 14 5) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111913 14 5)

theorem row111916 : ScalarRow table 0x111916 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111916 14 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111916 14 11)

theorem row111919 : ScalarRow table 0x111919 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111919 8 12) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111919 8 12)

theorem row11191c : ScalarRow table 0x11191c (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11191c 15) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11191c 15)

theorem row11191f : ScalarRow table 0x11191f (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11191f 15 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11191f 15 8)

theorem row111922 : ScalarRow table 0x111922 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111922 15 12) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111922 15 12)

theorem row111925 : ScalarRow table 0x111925 (Window.mk .plain .stack 0) .none .none (andR32Imm8Effect 0x111925 3 6 0x1) := by
  safe_andR32Imm8_plain0_none_none (andR32Imm8Effect 0x111925 3 6 0x1)

theorem row111928 : ScalarRow table 0x111928 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111928 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111928 8 0)

theorem row11192b : ScalarRow table 0x11192b (Window.mk .plain .stack 0) .none .none (notR64Effect 0x11192b 8) := by
  safe_notR64_plain0_none_none (notR64Effect 0x11192b 8)

theorem row11192e : ScalarRow table 0x11192e (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x11192e 8 6) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x11192e 8 6)

theorem row111931 : ScalarRow table 0x111931 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111931 8 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111931 8 0)

theorem row111934 : ScalarRow table 0x111934 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111934 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x111934 6 13 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111934 6 13 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111934 + BitVec.ofNat 64 6))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
