-- Generated from the linked ECDH Convert instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row107df0 : ScalarRow table 0x107df0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107df0 6 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107df0 6 0)

theorem row107df3 : ScalarRow table 0x107df3 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107df3 6 3) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107df3 6 3)

theorem row107df6 : ScalarRow table 0x107df6 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107df6 1 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107df6 1 0x0))

theorem row107dfa : ScalarRow table 0x107dfa (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107dfa 0 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107dfa 0 9)

theorem row107dfd : ScalarRow table 0x107dfd (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107dfd 14) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107dfd 14)

theorem row107e00 : ScalarRow table 0x107e00 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107e00 0 10) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107e00 0 10)

theorem row107e03 : ScalarRow table 0x107e03 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e03 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e03 2 0x0))

theorem row107e07 : ScalarRow table 0x107e07 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107e07 6 11) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107e07 6 11)

theorem row107e0a : ScalarRow table 0x107e0a (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x107e0a 1 8)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x107e0a 1 8))

theorem row107e0d : ScalarRow table 0x107e0d (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e0d 0 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e0d 0 0x0))

theorem row107e11 : ScalarRow table 0x107e11 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e11 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e11 2 0x0))

theorem row107e15 : ScalarRow table 0x107e15 (Window.mk .write (.operand (.base 7 .none) (0x107e15 + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x107e15 6 (.base 7 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x107e15 6 (.base 7 .none))

theorem row107e18 : ScalarRow table 0x107e18 (Window.mk .write (.operand (.base 7 (.d8 0x8)) (0x107e18 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x107e18 1 (.base 7 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x107e18 1 (.base 7 (.d8 0x8)))

theorem row107e1c : ScalarRow table 0x107e1c (Window.mk .write (.operand (.base 7 (.d8 0x10)) (0x107e1c + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x107e1c 0 (.base 7 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x107e1c 0 (.base 7 (.d8 0x10)))

theorem row107e20 : ScalarRow table 0x107e20 (Window.mk .write (.operand (.base 7 (.d8 0x18)) (0x107e20 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x107e20 2 (.base 7 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x107e20 2 (.base 7 (.d8 0x18)))

theorem row107e24 : ScalarRow table 0x107e24 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107e24 0 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107e24 0 7)

theorem row107e27 : ScalarRow table 0x107e27 (Window.mk .read .stack 8) .none .none (popR64Effect 0x107e27 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x107e27 1 3) .stack

theorem row107e28 : ScalarRow table 0x107e28 (Window.mk .read .stack 8) .none .none (popR64Effect 0x107e28 2 12) := by
  safe_popR64_read8_none_none (popR64Effect 0x107e28 2 12) .stack

theorem row107e2a : ScalarRow table 0x107e2a (Window.mk .read .stack 8) .none .none (popR64Effect 0x107e2a 2 13) := by
  safe_popR64_read8_none_none (popR64Effect 0x107e2a 2 13) .stack

theorem row107e2c : ScalarRow table 0x107e2c (Window.mk .read .stack 8) .none .none (popR64Effect 0x107e2c 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x107e2c 2 14) .stack

theorem row107e2e : ScalarRow table 0x107e2e (Window.mk .read .stack 8) .none .none (popR64Effect 0x107e2e 2 15) := by
  safe_popR64_read8_none_none (popR64Effect 0x107e2e 2 15) .stack


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
