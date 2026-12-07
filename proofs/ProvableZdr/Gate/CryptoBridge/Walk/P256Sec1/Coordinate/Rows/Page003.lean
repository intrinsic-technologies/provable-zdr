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
theorem row109064 : ScalarRow table 0x109064 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109064 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109064 0 14)

theorem row109067 : ScalarRow table 0x109067 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x109067 9) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x109067 9)

theorem row10906a : ScalarRow table 0x10906a (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10906a 9 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10906a 9 2)

theorem row10906d : ScalarRow table 0x10906d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10906d 15 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10906d 15 0)

theorem row109070 : ScalarRow table 0x109070 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109070 15 13) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109070 15 13)

theorem row109073 : ScalarRow table 0x109073 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109073 9 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109073 9 0x0))

theorem row109077 : ScalarRow table 0x109077 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109077 15 12) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109077 15 12)

theorem row10907a : ScalarRow table 0x10907a (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10907a 9 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10907a 9 0x0))

theorem row10907e : ScalarRow table 0x10907e (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10907e 3 6) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10907e 3 6)

theorem row109081 : ScalarRow table 0x109081 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109081 15 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109081 15 0x0))

theorem row109085 : ScalarRow table 0x109085 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109085 9 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109085 9 0x0))

theorem row109089 : ScalarRow table 0x109089 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x109089 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x109089 0 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x109089 0 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x109089 + BitVec.ofNat 64 5))

theorem row10908e : ScalarRow table 0x10908e (Window.mk .read (.operand (.base 0 (.d8 0x8)) (0x10908e + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x10908e 14 (.base 0 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x10908e 14 (.base 0 (.d8 0x8))) (.operand (.base 0 (.d8 0x8)) (0x10908e + BitVec.ofNat 64 4))

theorem row109092 : ScalarRow table 0x109092 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109092 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109092 0 14)

theorem row109095 : ScalarRow table 0x109095 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x109095 11) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x109095 11)

theorem row109098 : ScalarRow table 0x109098 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109098 15 8) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109098 15 8)

theorem row10909b : ScalarRow table 0x10909b (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x10909b 9 1)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x10909b 9 1))

theorem row10909e : ScalarRow table 0x10909e (Window.mk .plain .stack 0) .carry .none (atFlags (condHolds 2) (setccR8Effect 0x10909e 3 1)) := by
  safe_setccR8_plain0_carry_none (atFlags (condHolds 2) (setccR8Effect 0x10909e 3 1))

theorem row1090a1 : ScalarRow table 0x1090a1 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1090a1 9 0) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1090a1 9 0)

theorem row1090a4 : ScalarRow table 0x1090a4 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1090a4 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1090a4 2 0x0))

theorem row1090a8 : ScalarRow table 0x1090a8 (Window.mk .plain .stack 0) .none .carry (addR8Imm8Effect 0x1090a8 3 1 0xff) := by
  safe_addR8Imm8_plain0_none_carry (addR8Imm8Effect 0x1090a8 3 1 0xff)

theorem row1090ab : ScalarRow table 0x1090ab (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1090ab 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1090ab 2 0x0))

theorem row1090af : ScalarRow table 0x1090af (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x68)) (0x1090af + BitVec.ofNat 64 5)) 8) .carry .carry (movM64R64Effect 0x1090af 2 (.sib 4 none 0 (.d8 0x68))) := by
  safe_movM64R64_write8_carry_carry (movM64R64Effect 0x1090af 2 (.sib 4 none 0 (.d8 0x68)))

theorem row1090b4 : ScalarRow table 0x1090b4 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x7)) (0x1090b4 + BitVec.ofNat 64 5)) 1) .carry .none (atFlags (condHolds 2) (setccM8Effect 0x1090b4 5 (.sib 4 none 0 (.d8 0x7)))) := by
  safe_setccM8_write1_carry_none (atFlags (condHolds 2) (setccM8Effect 0x1090b4 5 (.sib 4 none 0 (.d8 0x7))))


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
