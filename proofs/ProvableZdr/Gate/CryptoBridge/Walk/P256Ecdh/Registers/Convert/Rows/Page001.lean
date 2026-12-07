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
theorem row107d54 : ScalarRow table 0x107d54 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107d54 12) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107d54 12)

theorem row107d57 : ScalarRow table 0x107d57 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d57 10 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d57 10 2)

theorem row107d5a : ScalarRow table 0x107d5a (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d5a 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d5a 8 0)

theorem row107d5d : ScalarRow table 0x107d5d (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107d5d 8 11) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107d5d 8 11)

theorem row107d60 : ScalarRow table 0x107d60 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d60 10 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d60 10 0x0))

theorem row107d64 : ScalarRow table 0x107d64 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d64 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d64 0 1)

theorem row107d67 : ScalarRow table 0x107d67 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107d67 14) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107d67 14)

theorem row107d6a : ScalarRow table 0x107d6a (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d6a 11 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d6a 11 2)

theorem row107d6d : ScalarRow table 0x107d6d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d6d 1 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d6d 1 0)

theorem row107d70 : ScalarRow table 0x107d70 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107d70 1 3) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107d70 1 3)

theorem row107d73 : ScalarRow table 0x107d73 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d73 11 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d73 11 0x0))

theorem row107d77 : ScalarRow table 0x107d77 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107d77 8 13) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107d77 8 13)

theorem row107d7a : ScalarRow table 0x107d7a (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x107d7a 10 9)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x107d7a 10 9))

theorem row107d7d : ScalarRow table 0x107d7d (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d7d 1 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d7d 1 0x0))

theorem row107d81 : ScalarRow table 0x107d81 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d81 11 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107d81 11 0x0))

theorem row107d85 : ScalarRow table 0x107d85 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x107d85 3 13 13) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x107d85 3 13 13)

theorem row107d88 : ScalarRow table 0x107d88 (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x107d88 + BitVec.ofNat 64 4)) 8) .none .carry (addR64M64Effect 0x107d88 8 (.base 6 (.d8 0x10))) := by
  safe_addR64M64_read8_none_carry (addR64M64Effect 0x107d88 8 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x107d88 + BitVec.ofNat 64 4))

theorem row107d8c : ScalarRow table 0x107d8c (Window.mk .plain .stack 0) .carry .none (atFlags (condHolds 2) (setccR8Effect 0x107d8c 4 13)) := by
  safe_setccR8_plain0_carry_none (atFlags (condHolds 2) (setccR8Effect 0x107d8c 4 13))

theorem row107d90 : ScalarRow table 0x107d90 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d90 0 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d90 0 8)

theorem row107d93 : ScalarRow table 0x107d93 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107d93 15) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107d93 15)

theorem row107d96 : ScalarRow table 0x107d96 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107d96 0 8) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107d96 0 8)

theorem row107d99 : ScalarRow table 0x107d99 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64R64Effect 0x107d99 13 2)) := by
  safe_adcR64R64_plain0_carry_none (atFlags StatusFlags.CF (adcR64R64Effect 0x107d99 13 2))

theorem row107d9c : ScalarRow table 0x107d9c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d9c 0 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d9c 0 8)

theorem row107d9f : ScalarRow table 0x107d9f (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107d9f 12) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107d9f 12)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
