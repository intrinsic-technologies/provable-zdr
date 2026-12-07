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
theorem row109270 : ScalarRow table 0x109270 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109270 10 6) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109270 10 6)

theorem row109273 : ScalarRow table 0x109273 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109273 9 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109273 9 0x0))

theorem row109277 : ScalarRow table 0x109277 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109277 11 12) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109277 11 12)

theorem row10927a : ScalarRow table 0x10927a (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10927a 10 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10927a 10 0x0))

theorem row10927e : ScalarRow table 0x10927e (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10927e 9 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10927e 9 0x0))

theorem row109282 : ScalarRow table 0x109282 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109282 9 15) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109282 9 15)

theorem row109285 : ScalarRow table 0x109285 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x7)) (0x109285 + BitVec.ofNat 64 6)) 1) .carry .carry (movzxR32M8Effect 0x109285 6 8 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movzxR32M8_read1_carry_carry (movzxR32M8Effect 0x109285 6 8 (.sib 4 none 0 (.d8 0x7))) (.operand (.sib 4 none 0 (.d8 0x7)) (0x109285 + BitVec.ofNat 64 6))

theorem row10928b : ScalarRow table 0x10928b (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10928b 8 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10928b 8 0x0))

theorem row10928f : ScalarRow table 0x10928f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x10928f + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x10928f 0 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x10928f 0 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x10928f + BitVec.ofNat 64 5))

theorem row109294 : ScalarRow table 0x109294 (Window.mk .read (.operand (.base 0 (.d8 0x18)) (0x109294 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x109294 6 (.base 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x109294 6 (.base 0 (.d8 0x18))) (.operand (.base 0 (.d8 0x18)) (0x109294 + BitVec.ofNat 64 4))

theorem row109298 : ScalarRow table 0x109298 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109298 0 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109298 0 6)

theorem row10929b : ScalarRow table 0x10929b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x60)) (0x10929b + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x10929b 5 (.sib 4 none 0 (.d8 0x60))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x10929b 5 (.sib 4 none 0 (.d8 0x60))) (.operand (.sib 4 none 0 (.d8 0x60)) (0x10929b + BitVec.ofNat 64 5))

theorem row1092a0 : ScalarRow table 0x1092a0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092a0 14 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092a0 14 2)

theorem row1092a3 : ScalarRow table 0x1092a3 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1092a3 10 1) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1092a3 10 1)

theorem row1092a6 : ScalarRow table 0x1092a6 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1092a6 9 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1092a6 9 0x0))

theorem row1092aa : ScalarRow table 0x1092aa (Window.mk .plain .stack 0) .carry .none (atFlags (condHolds 2) (setccR8Effect 0x1092aa 3 1)) := by
  safe_setccR8_plain0_carry_none (atFlags (condHolds 2) (setccR8Effect 0x1092aa 3 1))

theorem row1092ad : ScalarRow table 0x1092ad (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1092ad 9 0) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1092ad 9 0)

theorem row1092b0 : ScalarRow table 0x1092b0 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1092b0 14 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1092b0 14 0x0))

theorem row1092b4 : ScalarRow table 0x1092b4 (Window.mk .plain .stack 0) .none .carry (addR8Imm8Effect 0x1092b4 3 1 0xff) := by
  safe_addR8Imm8_plain0_none_carry (addR8Imm8Effect 0x1092b4 3 1 0xff)

theorem row1092b7 : ScalarRow table 0x1092b7 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1092b7 14 8)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1092b7 14 8))

theorem row1092ba : ScalarRow table 0x1092ba (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x18)) (0x1092ba + BitVec.ofNat 64 5)) 1) .carry .none (atFlags (condHolds 2) (setccM8Effect 0x1092ba 5 (.sib 4 none 0 (.d8 0x18)))) := by
  safe_setccM8_write1_carry_none (atFlags (condHolds 2) (setccM8Effect 0x1092ba 5 (.sib 4 none 0 (.d8 0x18))))

theorem row1092bf : ScalarRow table 0x1092bf (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092bf 0 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092bf 0 6)

theorem row1092c2 : ScalarRow table 0x1092c2 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x48)) (0x1092c2 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1092c2 5 (.sib 4 none 0 (.d8 0x48))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1092c2 5 (.sib 4 none 0 (.d8 0x48))) (.operand (.sib 4 none 0 (.d8 0x48)) (0x1092c2 + BitVec.ofNat 64 5))

theorem row1092c7 : ScalarRow table 0x1092c7 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092c7 1 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092c7 1 2)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
