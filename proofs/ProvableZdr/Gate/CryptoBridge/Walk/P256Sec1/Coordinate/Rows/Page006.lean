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
theorem row109167 : ScalarRow table 0x109167 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109167 1 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109167 1 0x0))

theorem row10916b : ScalarRow table 0x10916b (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10916b 14 6) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10916b 14 6)

theorem row10916e : ScalarRow table 0x10916e (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10916e 1 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10916e 1 0x0))

theorem row109172 : ScalarRow table 0x109172 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109172 8 10) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109172 8 10)

theorem row109175 : ScalarRow table 0x109175 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x38)) (0x109175 + BitVec.ofNat 64 5)) 8) .carry .carry (movM64R64Effect 0x109175 8 (.sib 4 none 0 (.d8 0x38))) := by
  safe_movM64R64_write8_carry_carry (movM64R64Effect 0x109175 8 (.sib 4 none 0 (.d8 0x38)))

theorem row10917a : ScalarRow table 0x10917a (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10917a 14 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10917a 14 0x0))

theorem row10917e : ScalarRow table 0x10917e (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10917e 1 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10917e 1 0x0))

theorem row109182 : ScalarRow table 0x109182 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x68)) (0x109182 + BitVec.ofNat 64 5)) 8) .none .carry (addR64M64Effect 0x109182 1 (.sib 4 none 0 (.d8 0x68))) := by
  safe_addR64M64_read8_none_carry (addR64M64Effect 0x109182 1 (.sib 4 none 0 (.d8 0x68))) (.operand (.sib 4 none 0 (.d8 0x68)) (0x109182 + BitVec.ofNat 64 5))

theorem row109187 : ScalarRow table 0x109187 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x7)) (0x109187 + BitVec.ofNat 64 5)) 1) .carry .carry (movzxR32M8Effect 0x109187 5 6 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movzxR32M8_read1_carry_carry (movzxR32M8Effect 0x109187 5 6 (.sib 4 none 0 (.d8 0x7))) (.operand (.sib 4 none 0 (.d8 0x7)) (0x109187 + BitVec.ofNat 64 5))

theorem row10918c : ScalarRow table 0x10918c (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10918c 6 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10918c 6 0x0))

theorem row109190 : ScalarRow table 0x109190 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x109190 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x109190 0 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x109190 0 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x109190 + BitVec.ofNat 64 5))

theorem row109195 : ScalarRow table 0x109195 (Window.mk .read (.operand (.base 0 (.d8 0x10)) (0x109195 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x109195 12 (.base 0 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x109195 12 (.base 0 (.d8 0x10))) (.operand (.base 0 (.d8 0x10)) (0x109195 + BitVec.ofNat 64 4))

theorem row109199 : ScalarRow table 0x109199 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109199 0 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109199 0 12)

theorem row10919c : ScalarRow table 0x10919c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x60)) (0x10919c + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x10919c 5 (.sib 4 none 0 (.d8 0x60))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x10919c 5 (.sib 4 none 0 (.d8 0x60))) (.operand (.sib 4 none 0 (.d8 0x60)) (0x10919c + BitVec.ofNat 64 5))

theorem row1091a1 : ScalarRow table 0x1091a1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091a1 15 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091a1 15 2)

theorem row1091a4 : ScalarRow table 0x1091a4 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1091a4 14 9) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1091a4 14 9)

theorem row1091a7 : ScalarRow table 0x1091a7 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1091a7 1 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1091a7 1 0x0))

theorem row1091ab : ScalarRow table 0x1091ab (Window.mk .plain .stack 0) .carry .none (atFlags (condHolds 2) (setccR8Effect 0x1091ab 3 2)) := by
  safe_setccR8_plain0_carry_none (atFlags (condHolds 2) (setccR8Effect 0x1091ab 3 2))

theorem row1091ae : ScalarRow table 0x1091ae (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1091ae 1 0) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1091ae 1 0)

theorem row1091b1 : ScalarRow table 0x1091b1 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1091b1 15 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1091b1 15 0x0))

theorem row1091b5 : ScalarRow table 0x1091b5 (Window.mk .plain .stack 0) .none .carry (addR8Imm8Effect 0x1091b5 3 2 0xff) := by
  safe_addR8Imm8_plain0_none_carry (addR8Imm8Effect 0x1091b5 3 2 0xff)

theorem row1091b8 : ScalarRow table 0x1091b8 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1091b8 15 6)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1091b8 15 6))

theorem row1091bb : ScalarRow table 0x1091bb (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x7)) (0x1091bb + BitVec.ofNat 64 5)) 1) .carry .none (atFlags (condHolds 2) (setccM8Effect 0x1091bb 5 (.sib 4 none 0 (.d8 0x7)))) := by
  safe_setccM8_write1_carry_none (atFlags (condHolds 2) (setccM8Effect 0x1091bb 5 (.sib 4 none 0 (.d8 0x7))))

theorem row1091c0 : ScalarRow table 0x1091c0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091c0 0 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091c0 0 12)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
