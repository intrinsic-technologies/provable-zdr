-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1127fa : ScalarRow table 0x1127fa (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1127fa 6) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1127fa 6)

theorem row1127fd : ScalarRow table 0x1127fd (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1127fd 6 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1127fd 6 3)

theorem row112800 : ScalarRow table 0x112800 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112800 6 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112800 6 8)

theorem row112803 : ScalarRow table 0x112803 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x7)) (0x112803 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x112803 4 2 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x112803 4 2 (.sib 4 none 0 (.d8 0x7)))

theorem row112807 : ScalarRow table 0x112807 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x7)) (0x112807 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x112807 5 2 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x112807 5 2 (.sib 4 none 0 (.d8 0x7))) (.operand (.sib 4 none 0 (.d8 0x7)) (0x112807 + BitVec.ofNat 64 5))

theorem row11280c : ScalarRow table 0x11280c (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11280c 15 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11280c 15 0)

theorem row11280f : ScalarRow table 0x11280f (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11280f 2) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11280f 2)

theorem row112812 : ScalarRow table 0x112812 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112812 2 15) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112812 2 15)

theorem row112815 : ScalarRow table 0x112815 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112815 2 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112815 2 0)

theorem row112818 : ScalarRow table 0x112818 (Window.mk .write (.operand (.base 7 .none) (0x112818 + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x112818 1 (.base 7 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112818 1 (.base 7 .none))

theorem row11281b : ScalarRow table 0x11281b (Window.mk .write (.operand (.base 7 (.d8 0x8)) (0x11281b + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x11281b 10 (.base 7 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11281b 10 (.base 7 (.d8 0x8)))

theorem row11281f : ScalarRow table 0x11281f (Window.mk .write (.operand (.base 7 (.d8 0x10)) (0x11281f + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x11281f 6 (.base 7 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11281f 6 (.base 7 (.d8 0x10)))

theorem row112823 : ScalarRow table 0x112823 (Window.mk .write (.operand (.base 7 (.d8 0x18)) (0x112823 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x112823 2 (.base 7 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112823 2 (.base 7 (.d8 0x18)))

theorem row112827 : ScalarRow table 0x112827 (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x112827 4 0x10) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x112827 4 0x10)

theorem row11282b : ScalarRow table 0x11282b (Window.mk .read .stack 8) .none .none (popR64Effect 0x11282b 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x11282b 1 3) .stack

theorem row11282c : ScalarRow table 0x11282c (Window.mk .read .stack 8) .none .none (popR64Effect 0x11282c 2 12) := by
  safe_popR64_read8_none_none (popR64Effect 0x11282c 2 12) .stack

theorem row11282e : ScalarRow table 0x11282e (Window.mk .read .stack 8) .none .none (popR64Effect 0x11282e 2 13) := by
  safe_popR64_read8_none_none (popR64Effect 0x11282e 2 13) .stack

theorem row112830 : ScalarRow table 0x112830 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112830 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x112830 2 14) .stack

theorem row112832 : ScalarRow table 0x112832 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112832 2 15) := by
  safe_popR64_read8_none_none (popR64Effect 0x112832 2 15) .stack

theorem row112834 : ScalarRow table 0x112834 (Window.mk .ret .stack 8) .none .none (retEffect) := by
  safe_ret_ret8_none_none (retEffect) .stack


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
