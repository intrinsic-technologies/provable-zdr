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
theorem row109111 : ScalarRow table 0x109111 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109111 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109111 5 0x0))

theorem row109115 : ScalarRow table 0x109115 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109115 13 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109115 13 0x0))

theorem row109119 : ScalarRow table 0x109119 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109119 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109119 0 14)

theorem row10911c : ScalarRow table 0x10911c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x58)) (0x10911c + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x10911c 5 (.sib 4 none 0 (.d8 0x58))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x10911c 5 (.sib 4 none 0 (.d8 0x58))) (.operand (.sib 4 none 0 (.d8 0x58)) (0x10911c + BitVec.ofNat 64 5))

theorem row109121 : ScalarRow table 0x109121 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109121 12 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109121 12 2)

theorem row109124 : ScalarRow table 0x109124 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109124 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109124 8 0)

theorem row109127 : ScalarRow table 0x109127 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109127 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109127 0 1)

theorem row10912a : ScalarRow table 0x10912a (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x10912a + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x10912a 5 (.sib 4 none 0 (.d8 0x28))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x10912a 5 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x10912a + BitVec.ofNat 64 5))

theorem row10912f : ScalarRow table 0x10912f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10912f 10 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10912f 10 0)

theorem row109132 : ScalarRow table 0x109132 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109132 6 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109132 6 2)

theorem row109135 : ScalarRow table 0x109135 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109135 11 3) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109135 11 3)

theorem row109138 : ScalarRow table 0x109138 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x38)) (0x109138 + BitVec.ofNat 64 5)) 8) .carry .carry (atFlags StatusFlags.CF (adcR64M64Effect 0x109138 10 (.sib 4 none 0 (.d8 0x38)))) := by
  safe_adcR64M64_read8_carry_carry (atFlags StatusFlags.CF (adcR64M64Effect 0x109138 10 (.sib 4 none 0 (.d8 0x38)))) (.operand (.sib 4 none 0 (.d8 0x38)) (0x109138 + BitVec.ofNat 64 5))

theorem row10913d : ScalarRow table 0x10913d (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10913d 6 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10913d 6 0x0))

theorem row109141 : ScalarRow table 0x109141 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109141 10 13) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109141 10 13)

theorem row109144 : ScalarRow table 0x109144 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109144 6 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109144 6 0x0))

theorem row109148 : ScalarRow table 0x109148 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109148 11 5) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109148 11 5)

theorem row10914b : ScalarRow table 0x10914b (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10914b 10 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10914b 10 0x0))

theorem row10914f : ScalarRow table 0x10914f (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10914f 6 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10914f 6 0x0))

theorem row109153 : ScalarRow table 0x109153 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109153 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109153 0 1)

theorem row109156 : ScalarRow table 0x109156 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x40)) (0x109156 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x109156 5 (.sib 4 none 0 (.d8 0x40))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x109156 5 (.sib 4 none 0 (.d8 0x40))) (.operand (.sib 4 none 0 (.d8 0x40)) (0x109156 + BitVec.ofNat 64 5))

theorem row10915b : ScalarRow table 0x10915b (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10915b 14 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10915b 14 0)

theorem row10915e : ScalarRow table 0x10915e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10915e 1 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10915e 1 2)

theorem row109161 : ScalarRow table 0x109161 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109161 8 15) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109161 8 15)

theorem row109164 : ScalarRow table 0x109164 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x109164 14 12)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x109164 14 12))


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
