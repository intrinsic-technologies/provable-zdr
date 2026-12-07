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
theorem row107d00 : ScalarRow table 0x107d00 (Window.mk .write .push 8) .none .none (pushR64Effect 0x107d00 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x107d00 2 15)

theorem row107d02 : ScalarRow table 0x107d02 (Window.mk .write .push 8) .none .none (pushR64Effect 0x107d02 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x107d02 2 14)

theorem row107d04 : ScalarRow table 0x107d04 (Window.mk .write .push 8) .none .none (pushR64Effect 0x107d04 2 13) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x107d04 2 13)

theorem row107d06 : ScalarRow table 0x107d06 (Window.mk .write .push 8) .none .none (pushR64Effect 0x107d06 2 12) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x107d06 2 12)

theorem row107d08 : ScalarRow table 0x107d08 (Window.mk .write .push 8) .none .none (pushR64Effect 0x107d08 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x107d08 1 3)

theorem row107d09 : ScalarRow table 0x107d09 (Window.mk .read (.operand (.base 6 .none) (0x107d09 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x107d09 0 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x107d09 0 (.base 6 .none)) (.operand (.base 6 .none) (0x107d09 + BitVec.ofNat 64 3))

theorem row107d0c : ScalarRow table 0x107d0c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d0c 11 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d0c 11 0)

theorem row107d0f : ScalarRow table 0x107d0f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d0f 1 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d0f 1 0)

theorem row107d12 : ScalarRow table 0x107d12 (Window.mk .plain .stack 0) .none .none (shlR64Effect 0x107d12 4 1 32) := by
  safe_shlR64_plain0_none_none (shlR64Effect 0x107d12 4 1 32)

theorem row107d16 : ScalarRow table 0x107d16 (Window.mk .plain .stack 0) .none .none (movR64Imm64Effect 0x107d16 14 0xffffffff00000001) := by
  safe_movR64Imm64_plain0_none_none (movR64Imm64Effect 0x107d16 14 0xffffffff00000001)

theorem row107d20 : ScalarRow table 0x107d20 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107d20 14) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107d20 14)

theorem row107d23 : ScalarRow table 0x107d23 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d23 9 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d23 9 0)

theorem row107d26 : ScalarRow table 0x107d26 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d26 3 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d26 3 2)

theorem row107d29 : ScalarRow table 0x107d29 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x107d29 4 11 32) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x107d29 4 11 32)

theorem row107d2d : ScalarRow table 0x107d2d (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x107d2d 3 13 13) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x107d2d 3 13 13)

theorem row107d30 : ScalarRow table 0x107d30 (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x107d30 + BitVec.ofNat 64 4)) 8) .none .carry (addR64M64Effect 0x107d30 1 (.base 6 (.d8 0x8))) := by
  safe_addR64M64_read8_none_carry (addR64M64Effect 0x107d30 1 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x107d30 + BitVec.ofNat 64 4))

theorem row107d34 : ScalarRow table 0x107d34 (Window.mk .plain .stack 0) .carry .none (atFlags (condHolds 2) (setccR8Effect 0x107d34 4 13)) := by
  safe_setccR8_plain0_carry_none (atFlags (condHolds 2) (setccR8Effect 0x107d34 4 13))

theorem row107d38 : ScalarRow table 0x107d38 (Window.mk .plain .stack 0) .none .none (movR64Imm32Effect 0x107d38 15 0xffffffff) := by
  safe_movR64Imm32_plain0_none_none (movR64Imm32Effect 0x107d38 15 0xffffffff)

theorem row107d3f : ScalarRow table 0x107d3f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d3f 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d3f 0 1)

theorem row107d42 : ScalarRow table 0x107d42 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107d42 15) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107d42 15)

theorem row107d45 : ScalarRow table 0x107d45 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107d45 0 1) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107d45 0 1)

theorem row107d48 : ScalarRow table 0x107d48 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64R64Effect 0x107d48 13 2)) := by
  safe_adcR64R64_plain0_carry_none (atFlags StatusFlags.CF (adcR64R64Effect 0x107d48 13 2))

theorem row107d4b : ScalarRow table 0x107d4b (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x107d4b 6 12 0xffffffff) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x107d4b 6 12 0xffffffff)

theorem row107d51 : ScalarRow table 0x107d51 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107d51 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107d51 0 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
