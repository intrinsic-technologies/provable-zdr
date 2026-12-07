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
theorem row109378 : ScalarRow table 0x109378 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109378 0 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109378 0 0x0))

theorem row10937c : ScalarRow table 0x10937c (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10937c 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10937c 2 0x0))

theorem row109380 : ScalarRow table 0x109380 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x109380 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x109380 6 10 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x109380 6 10 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x109380 + BitVec.ofNat 64 6))

theorem row109386 : ScalarRow table 0x109386 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109386 2 14) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109386 2 14)

theorem row109389 : ScalarRow table 0x109389 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109389 10 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109389 10 0x0))

theorem row10938d : ScalarRow table 0x10938d (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10938d 0 9) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10938d 0 9)

theorem row109390 : ScalarRow table 0x109390 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109390 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109390 2 0x0))

theorem row109394 : ScalarRow table 0x109394 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x109394 + BitVec.ofNat 64 5)) 1) .carry .carry (atFlags (condHolds 2) (setccM8Effect 0x109394 5 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_setccM8_write1_carry_carry (atFlags (condHolds 2) (setccM8Effect 0x109394 5 (.sib 4 none 0 (.d8 0x10))))

theorem row109399 : ScalarRow table 0x109399 (Window.mk .plain .stack 0) .carry .carry (movR64R64Effect 0x109399 15 10) := by
  safe_movR64R64_plain0_carry_carry (movR64R64Effect 0x109399 15 10)

theorem row10939c : ScalarRow table 0x10939c (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10939c 15 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10939c 15 0x0))

theorem row1093a0 : ScalarRow table 0x1093a0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1093a0 8 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1093a0 8 1)

theorem row1093a3 : ScalarRow table 0x1093a3 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x1093a3 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x1093a3 14 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1093a3 14 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x1093a3 + BitVec.ofNat 64 5))

theorem row1093a8 : ScalarRow table 0x1093a8 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1093a8 8 14) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1093a8 8 14)

theorem row1093ab : ScalarRow table 0x1093ab (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1093ab 9 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1093ab 9 1)

theorem row1093ae : ScalarRow table 0x1093ae (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1093ae 9) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1093ae 9)

theorem row1093b1 : ScalarRow table 0x1093b1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1093b1 11 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1093b1 11 14)

theorem row1093b4 : ScalarRow table 0x1093b4 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1093b4 11 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1093b4 11 9)

theorem row1093b7 : ScalarRow table 0x1093b7 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1093b7 9 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1093b7 9 14)

theorem row1093ba : ScalarRow table 0x1093ba (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1093ba 9 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1093ba 9 8)

theorem row1093bd : ScalarRow table 0x1093bd (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1093bd 9 11) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1093bd 9 11)

theorem row1093c0 : ScalarRow table 0x1093c0 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1093c0 4 9 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1093c0 4 9 63)

theorem row1093c4 : ScalarRow table 0x1093c4 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1093c4 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1093c4 9 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1093c4 9 (.sib 4 none 0 (.d8 0x8)))

theorem row1093c9 : ScalarRow table 0x1093c9 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1093c9 3 (.sib 4 none 0 (.d8 0x8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1093c9 3 (.sib 4 none 0 (.d8 0x8)))

theorem row1093ce : ScalarRow table 0x1093ce (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x1093ce 3 9 9) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x1093ce 3 9 9)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
