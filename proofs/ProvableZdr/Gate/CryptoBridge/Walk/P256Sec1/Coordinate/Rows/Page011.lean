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
theorem row109322 : ScalarRow table 0x109322 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x58)) (0x109322 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x109322 5 (.sib 4 none 0 (.d8 0x58))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x109322 5 (.sib 4 none 0 (.d8 0x58))) (.operand (.sib 4 none 0 (.d8 0x58)) (0x109322 + BitVec.ofNat 64 5))

theorem row109327 : ScalarRow table 0x109327 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109327 13 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109327 13 2)

theorem row10932a : ScalarRow table 0x10932a (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10932a 6 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10932a 6 0)

theorem row10932d : ScalarRow table 0x10932d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10932d 0 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10932d 0 15)

theorem row109330 : ScalarRow table 0x109330 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x109330 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x109330 5 (.sib 4 none 0 (.d8 0x28))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x109330 5 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x109330 + BitVec.ofNat 64 5))

theorem row109335 : ScalarRow table 0x109335 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109335 3 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109335 3 0)

theorem row109338 : ScalarRow table 0x109338 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109338 5 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109338 5 2)

theorem row10933b : ScalarRow table 0x10933b (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10933b 1 11) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10933b 1 11)

theorem row10933e : ScalarRow table 0x10933e (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x10933e + BitVec.ofNat 64 5)) 8) .carry .carry (atFlags StatusFlags.CF (adcR64M64Effect 0x10933e 3 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_adcR64M64_read8_carry_carry (atFlags StatusFlags.CF (adcR64M64Effect 0x10933e 3 (.sib 4 none 0 (.d8 0x10)))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x10933e + BitVec.ofNat 64 5))

theorem row109343 : ScalarRow table 0x109343 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109343 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109343 5 0x0))

theorem row109347 : ScalarRow table 0x109347 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109347 3 8) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109347 3 8)

theorem row10934a : ScalarRow table 0x10934a (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10934a 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10934a 5 0x0))

theorem row10934e : ScalarRow table 0x10934e (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10934e 1 12) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10934e 1 12)

theorem row109351 : ScalarRow table 0x109351 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109351 3 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109351 3 0x0))

theorem row109355 : ScalarRow table 0x109355 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109355 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109355 5 0x0))

theorem row109359 : ScalarRow table 0x109359 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109359 0 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109359 0 15)

theorem row10935c : ScalarRow table 0x10935c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x40)) (0x10935c + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x10935c 12 (.sib 4 none 0 (.d8 0x40))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x10935c 12 (.sib 4 none 0 (.d8 0x40))) (.operand (.sib 4 none 0 (.d8 0x40)) (0x10935c + BitVec.ofNat 64 5))

theorem row109361 : ScalarRow table 0x109361 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x109361 12) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x109361 12)

theorem row109364 : ScalarRow table 0x109364 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109364 6 10) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109364 6 10)

theorem row109367 : ScalarRow table 0x109367 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x109367 0 13)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x109367 0 13))

theorem row10936a : ScalarRow table 0x10936a (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10936a 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10936a 2 0x0))

theorem row10936e : ScalarRow table 0x10936e (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10936e 0 5) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10936e 0 5)

theorem row109371 : ScalarRow table 0x109371 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109371 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109371 2 0x0))

theorem row109375 : ScalarRow table 0x109375 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109375 6 3) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109375 6 3)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
