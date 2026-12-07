-- Generated from the linked coordinate Montgomery multiplier.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row109479 : ScalarRow table 0x109479 (Window.mk .plain .stack 0) .none .zero (testR64R64Effect 0x109479 15 15) := by
  safe_testR64R64_plain0_none_zero (testR64R64Effect 0x109479 15 15)

theorem row10947c : ScalarRow table 0x10947c (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 4) (setccR8Effect 0x10947c 4 5)) := by
  safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x10947c 4 5))

theorem row109480 : ScalarRow table 0x109480 (Window.mk .plain .stack 0) .none .none (andR8R8Effect 0x109480 3 5 13) := by
  safe_andR8R8_plain0_none_none (andR8R8Effect 0x109480 3 5 13)

theorem row109483 : ScalarRow table 0x109483 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x109483 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x109483 5 5 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x109483 5 5 (.sib 4 none 0 (.d8 0x8)))

theorem row109488 : ScalarRow table 0x109488 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x109488 15 (.sib 4 none 0 (.d8 0x8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x109488 15 (.sib 4 none 0 (.d8 0x8)))

theorem row10948d : ScalarRow table 0x10948d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x10948d + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x10948d 6 15 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10948d 6 15 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x10948d + BitVec.ofNat 64 6))

theorem row109493 : ScalarRow table 0x109493 (Window.mk .plain .stack 0) .none .none (decR64Effect 0x109493 15) := by
  safe_decR64_plain0_none_none (decR64Effect 0x109493 15)

theorem row109496 : ScalarRow table 0x109496 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x109496 15 13) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x109496 15 13)

theorem row109499 : ScalarRow table 0x109499 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x109499 4 15 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x109499 4 15 63)

theorem row10949d : ScalarRow table 0x10949d (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x10949d + BitVec.ofNat 64 5)) 1) .none .carry (addM8Imm8Effect 0x10949d 5 (.sib 4 none 0 (.d8 0x10)) 0xff) := by
  safe_addM8Imm8_write1_none_carry (addM8Imm8Effect 0x10949d 5 (.sib 4 none 0 (.d8 0x10)) 0xff) (.operand (.sib 4 none 0 (.d8 0x10)) (0x10949d + BitVec.ofNat 64 5))

theorem row1094a2 : ScalarRow table 0x1094a2 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64R64Effect 0x1094a2 15 10)) := by
  safe_adcR64R64_plain0_carry_none (atFlags StatusFlags.CF (adcR64R64Effect 0x1094a2 15 10))

theorem row1094a5 : ScalarRow table 0x1094a5 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1094a5 4 15 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1094a5 4 15 63)

theorem row1094a9 : ScalarRow table 0x1094a9 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094a9 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1094a9 15 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1094a9 15 (.sib 4 none 0 (.d8 0x8)))

theorem row1094ae : ScalarRow table 0x1094ae (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1094ae 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1094ae 10 (.sib 4 none 0 (.d8 0x8)))

theorem row1094b3 : ScalarRow table 0x1094b3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094b3 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1094b3 5 5 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1094b3 5 5 (.sib 4 none 0 (.d8 0x8)))

theorem row1094b8 : ScalarRow table 0x1094b8 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094b8 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x1094b8 6 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1094b8 6 10 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094b8 + BitVec.ofNat 64 6))

theorem row1094be : ScalarRow table 0x1094be (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1094be 1 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1094be 1 8)

theorem row1094c1 : ScalarRow table 0x1094c1 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1094c1 10) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1094c1 10)

theorem row1094c4 : ScalarRow table 0x1094c4 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1094c4 10 1) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1094c4 10 1)

theorem row1094c7 : ScalarRow table 0x1094c7 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1094c7 10 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1094c7 10 8)

theorem row1094ca : ScalarRow table 0x1094ca (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094ca + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1094ca 5 5 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1094ca 5 5 (.sib 4 none 0 (.d8 0x8)))

theorem row1094cf : ScalarRow table 0x1094cf (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094cf + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1094cf 5 1 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1094cf 5 1 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094cf + BitVec.ofNat 64 5))

theorem row1094d4 : ScalarRow table 0x1094d4 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1094d4 6 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1094d4 6 9)

theorem row1094d7 : ScalarRow table 0x1094d7 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1094d7 1) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1094d7 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
