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
theorem row107da2 : ScalarRow table 0x107da2 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107da2 3 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107da2 3 2)

theorem row107da5 : ScalarRow table 0x107da5 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107da5 9 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107da5 9 0)

theorem row107da8 : ScalarRow table 0x107da8 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107da8 9 10) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107da8 9 10)

theorem row107dab : ScalarRow table 0x107dab (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dab 3 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dab 3 0x0))

theorem row107daf : ScalarRow table 0x107daf (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107daf 0 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107daf 0 8)

theorem row107db2 : ScalarRow table 0x107db2 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107db2 14) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107db2 14)

theorem row107db5 : ScalarRow table 0x107db5 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107db5 10 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107db5 10 2)

theorem row107db8 : ScalarRow table 0x107db8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107db8 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107db8 8 0)

theorem row107dbb : ScalarRow table 0x107dbb (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107dbb 8 11) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107dbb 8 11)

theorem row107dbe : ScalarRow table 0x107dbe (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dbe 10 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dbe 10 0x0))

theorem row107dc2 : ScalarRow table 0x107dc2 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107dc2 9 13) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107dc2 9 13)

theorem row107dc5 : ScalarRow table 0x107dc5 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x107dc5 3 1)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x107dc5 3 1))

theorem row107dc8 : ScalarRow table 0x107dc8 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dc8 8 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dc8 8 0x0))

theorem row107dcc : ScalarRow table 0x107dcc (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dcc 10 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dcc 10 0x0))

theorem row107dd0 : ScalarRow table 0x107dd0 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x107dd0 3 11 11) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x107dd0 3 11 11)

theorem row107dd3 : ScalarRow table 0x107dd3 (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x107dd3 + BitVec.ofNat 64 4)) 8) .none .carry (addR64M64Effect 0x107dd3 9 (.base 6 (.d8 0x18))) := by
  safe_addR64M64_read8_none_carry (addR64M64Effect 0x107dd3 9 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x107dd3 + BitVec.ofNat 64 4))

theorem row107dd7 : ScalarRow table 0x107dd7 (Window.mk .plain .stack 0) .carry .none (atFlags (condHolds 2) (setccR8Effect 0x107dd7 4 11)) := by
  safe_setccR8_plain0_carry_none (atFlags (condHolds 2) (setccR8Effect 0x107dd7 4 11))

theorem row107ddb : ScalarRow table 0x107ddb (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107ddb 0 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107ddb 0 9)

theorem row107dde : ScalarRow table 0x107dde (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107dde 15) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107dde 15)

theorem row107de1 : ScalarRow table 0x107de1 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x107de1 0 9) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x107de1 0 9)

theorem row107de4 : ScalarRow table 0x107de4 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64R64Effect 0x107de4 11 2)) := by
  safe_adcR64R64_plain0_carry_none (atFlags StatusFlags.CF (adcR64R64Effect 0x107de4 11 2))

theorem row107de7 : ScalarRow table 0x107de7 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107de7 0 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107de7 0 9)

theorem row107dea : ScalarRow table 0x107dea (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x107dea 12) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x107dea 12)

theorem row107ded : ScalarRow table 0x107ded (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x107ded 1 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x107ded 1 2)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
