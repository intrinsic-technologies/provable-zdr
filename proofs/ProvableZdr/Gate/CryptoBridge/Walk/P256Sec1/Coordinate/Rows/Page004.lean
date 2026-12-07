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
theorem row1090b9 : ScalarRow table 0x1090b9 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090b9 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090b9 0 14)

theorem row1090bc : ScalarRow table 0x1090bc (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x48)) (0x1090bc + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1090bc 5 (.sib 4 none 0 (.d8 0x48))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1090bc 5 (.sib 4 none 0 (.d8 0x48))) (.operand (.sib 4 none 0 (.d8 0x48)) (0x1090bc + BitVec.ofNat 64 5))

theorem row1090c1 : ScalarRow table 0x1090c1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090c1 6 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090c1 6 2)

theorem row1090c4 : ScalarRow table 0x1090c4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090c4 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090c4 8 0)

theorem row1090c7 : ScalarRow table 0x1090c7 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1090c7 1 (.sib 0 (some 10) 0 .none)) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1090c7 1 (.sib 0 (some 10) 0 .none))

theorem row1090cb : ScalarRow table 0x1090cb (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x50)) (0x1090cb + BitVec.ofNat 64 6)) 8) .none .none (imulR64M64Effect 0x1090cb 6 1 (.sib 4 none 0 (.d8 0x50))) := by
  safe_imulR64M64_read8_none_none (imulR64M64Effect 0x1090cb 6 1 (.sib 4 none 0 (.d8 0x50))) (.operand (.sib 4 none 0 (.d8 0x50)) (0x1090cb + BitVec.ofNat 64 6))

theorem row1090d1 : ScalarRow table 0x1090d1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090d1 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090d1 0 1)

theorem row1090d4 : ScalarRow table 0x1090d4 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x30)) (0x1090d4 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1090d4 5 (.sib 4 none 0 (.d8 0x30))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1090d4 5 (.sib 4 none 0 (.d8 0x30))) (.operand (.sib 4 none 0 (.d8 0x30)) (0x1090d4 + BitVec.ofNat 64 5))

theorem row1090d9 : ScalarRow table 0x1090d9 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090d9 12 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090d9 12 0)

theorem row1090dc : ScalarRow table 0x1090dc (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090dc 13 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090dc 13 2)

theorem row1090df : ScalarRow table 0x1090df (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1090df 10 8) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1090df 10 8)

theorem row1090e2 : ScalarRow table 0x1090e2 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1090e2 12 6)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1090e2 12 6))

theorem row1090e5 : ScalarRow table 0x1090e5 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1090e5 13 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1090e5 13 0x0))

theorem row1090e9 : ScalarRow table 0x1090e9 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090e9 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090e9 0 1)

theorem row1090ec : ScalarRow table 0x1090ec (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x1090ec + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1090ec 5 (.sib 4 none 0 (.d8 0x20))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1090ec 5 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x1090ec + BitVec.ofNat 64 5))

theorem row1090f1 : ScalarRow table 0x1090f1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090f1 5 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090f1 5 2)

theorem row1090f4 : ScalarRow table 0x1090f4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090f4 6 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090f4 6 0)

theorem row1090f7 : ScalarRow table 0x1090f7 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090f7 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090f7 0 14)

theorem row1090fa : ScalarRow table 0x1090fa (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1090fa + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1090fa 5 (.sib 4 none 0 (.d8 0x10))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1090fa 5 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1090fa + BitVec.ofNat 64 5))

theorem row1090ff : ScalarRow table 0x1090ff (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1090ff 11 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1090ff 11 0)

theorem row109102 : ScalarRow table 0x109102 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x38)) (0x109102 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x109102 2 (.sib 4 none 0 (.d8 0x38))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109102 2 (.sib 4 none 0 (.d8 0x38)))

theorem row109107 : ScalarRow table 0x109107 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109107 5 12) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109107 5 12)

theorem row10910a : ScalarRow table 0x10910a (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10910a 13 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10910a 13 0x0))

theorem row10910e : ScalarRow table 0x10910e (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10910e 6 10) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10910e 6 10)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
