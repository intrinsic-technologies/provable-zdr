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
theorem row108fbd : ScalarRow table 0x108fbd (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x108fbd 15) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x108fbd 15)

theorem row108fc0 : ScalarRow table 0x108fc0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fc0 12 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fc0 12 2)

theorem row108fc3 : ScalarRow table 0x108fc3 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fc3 13 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fc3 13 0)

theorem row108fc6 : ScalarRow table 0x108fc6 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fc6 0 11) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fc6 0 11)

theorem row108fc9 : ScalarRow table 0x108fc9 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x108fc9 10) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x108fc9 10)

theorem row108fcc : ScalarRow table 0x108fcc (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fcc 15 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fcc 15 0)

theorem row108fcf : ScalarRow table 0x108fcf (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fcf 8 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fcf 8 2)

theorem row108fd2 : ScalarRow table 0x108fd2 (Window.mk .read (.operand (.base 1 (.d8 0x8)) (0x108fd2 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x108fd2 2 (.base 1 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x108fd2 2 (.base 1 (.d8 0x8))) (.operand (.base 1 (.d8 0x8)) (0x108fd2 + BitVec.ofNat 64 4))

theorem row108fd6 : ScalarRow table 0x108fd6 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x30)) (0x108fd6 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x108fd6 2 (.sib 4 none 0 (.d8 0x30))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x108fd6 2 (.sib 4 none 0 (.d8 0x30)))

theorem row108fdb : ScalarRow table 0x108fdb (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fdb 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fdb 0 14)

theorem row108fde : ScalarRow table 0x108fde (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x108fde 2) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x108fde 2)

theorem row108fe1 : ScalarRow table 0x108fe1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fe1 5 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fe1 5 2)

theorem row108fe4 : ScalarRow table 0x108fe4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fe4 10 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fe4 10 0)

theorem row108fe7 : ScalarRow table 0x108fe7 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x108fe7 10 3) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x108fe7 10 3)

theorem row108fea : ScalarRow table 0x108fea (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108fea 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108fea 5 0x0))

theorem row108fee : ScalarRow table 0x108fee (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x108fee 10 12) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x108fee 10 12)

theorem row108ff1 : ScalarRow table 0x108ff1 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108ff1 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108ff1 5 0x0))

theorem row108ff5 : ScalarRow table 0x108ff5 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x108ff5 13 6) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x108ff5 13 6)

theorem row108ff8 : ScalarRow table 0x108ff8 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108ff8 10 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108ff8 10 0x0))

theorem row108ffc : ScalarRow table 0x108ffc (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108ffc 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x108ffc 5 0x0))

theorem row109000 : ScalarRow table 0x109000 (Window.mk .read (.operand (.base 9 (.d8 0x10)) (0x109000 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x109000 2 (.base 9 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x109000 2 (.base 9 (.d8 0x10))) (.operand (.base 9 (.d8 0x10)) (0x109000 + BitVec.ofNat 64 4))

theorem row109004 : ScalarRow table 0x109004 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x58)) (0x109004 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x109004 2 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109004 2 (.sib 4 none 0 (.d8 0x58)))

theorem row109009 : ScalarRow table 0x109009 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109009 0 11) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109009 0 11)

theorem row10900c : ScalarRow table 0x10900c (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x10900c 2) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x10900c 2)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
