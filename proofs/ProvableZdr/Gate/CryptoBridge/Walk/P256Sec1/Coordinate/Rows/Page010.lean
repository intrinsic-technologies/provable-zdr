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
theorem row1092ca : ScalarRow table 0x1092ca (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092ca 12 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092ca 12 0)

theorem row1092cd : ScalarRow table 0x1092cd (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1092cd 15 (.sib 0 (some 3) 0 .none)) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1092cd 15 (.sib 0 (some 3) 0 .none))

theorem row1092d1 : ScalarRow table 0x1092d1 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x50)) (0x1092d1 + BitVec.ofNat 64 6)) 8) .none .none (imulR64M64Effect 0x1092d1 6 15 (.sib 4 none 0 (.d8 0x50))) := by
  safe_imulR64M64_read8_none_none (imulR64M64Effect 0x1092d1 6 15 (.sib 4 none 0 (.d8 0x50))) (.operand (.sib 4 none 0 (.d8 0x50)) (0x1092d1 + BitVec.ofNat 64 6))

theorem row1092d7 : ScalarRow table 0x1092d7 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092d7 0 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092d7 0 15)

theorem row1092da : ScalarRow table 0x1092da (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x30)) (0x1092da + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1092da 5 (.sib 4 none 0 (.d8 0x30))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1092da 5 (.sib 4 none 0 (.d8 0x30))) (.operand (.sib 4 none 0 (.d8 0x30)) (0x1092da + BitVec.ofNat 64 5))

theorem row1092df : ScalarRow table 0x1092df (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092df 5 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092df 5 0)

theorem row1092e2 : ScalarRow table 0x1092e2 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092e2 8 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092e2 8 2)

theorem row1092e5 : ScalarRow table 0x1092e5 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1092e5 3 12) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1092e5 3 12)

theorem row1092e8 : ScalarRow table 0x1092e8 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1092e8 5 1)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1092e8 5 1))

theorem row1092eb : ScalarRow table 0x1092eb (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1092eb 8 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1092eb 8 0x0))

theorem row1092ef : ScalarRow table 0x1092ef (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092ef 0 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092ef 0 15)

theorem row1092f2 : ScalarRow table 0x1092f2 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x1092f2 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1092f2 5 (.sib 4 none 0 (.d8 0x20))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1092f2 5 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x1092f2 + BitVec.ofNat 64 5))

theorem row1092f7 : ScalarRow table 0x1092f7 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092f7 12 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092f7 12 2)

theorem row1092fa : ScalarRow table 0x1092fa (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092fa 13 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092fa 13 0)

theorem row1092fd : ScalarRow table 0x1092fd (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1092fd 0 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1092fd 0 6)

theorem row109300 : ScalarRow table 0x109300 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x109300 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x109300 5 (.sib 4 none 0 (.d8 0x10))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x109300 5 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x109300 + BitVec.ofNat 64 5))

theorem row109305 : ScalarRow table 0x109305 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109305 1 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109305 1 0)

theorem row109308 : ScalarRow table 0x109308 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x109308 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x109308 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109308 2 (.sib 4 none 0 (.d8 0x10)))

theorem row10930d : ScalarRow table 0x10930d (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10930d 12 5) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10930d 12 5)

theorem row109310 : ScalarRow table 0x109310 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109310 8 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109310 8 0x0))

theorem row109314 : ScalarRow table 0x109314 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109314 13 3) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109314 13 3)

theorem row109317 : ScalarRow table 0x109317 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109317 12 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109317 12 0x0))

theorem row10931b : ScalarRow table 0x10931b (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10931b 8 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10931b 8 0x0))

theorem row10931f : ScalarRow table 0x10931f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10931f 0 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10931f 0 6)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
