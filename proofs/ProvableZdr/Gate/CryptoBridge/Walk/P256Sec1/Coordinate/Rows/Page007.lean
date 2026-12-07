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
theorem row1091c3 : ScalarRow table 0x1091c3 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x48)) (0x1091c3 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1091c3 5 (.sib 4 none 0 (.d8 0x48))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1091c3 5 (.sib 4 none 0 (.d8 0x48))) (.operand (.sib 4 none 0 (.d8 0x48)) (0x1091c3 + BitVec.ofNat 64 5))

theorem row1091c8 : ScalarRow table 0x1091c8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091c8 6 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091c8 6 2)

theorem row1091cb : ScalarRow table 0x1091cb (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091cb 10 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091cb 10 0)

theorem row1091ce : ScalarRow table 0x1091ce (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1091ce 9 (.sib 0 (some 11) 0 .none)) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1091ce 9 (.sib 0 (some 11) 0 .none))

theorem row1091d2 : ScalarRow table 0x1091d2 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x50)) (0x1091d2 + BitVec.ofNat 64 6)) 8) .none .none (imulR64M64Effect 0x1091d2 6 9 (.sib 4 none 0 (.d8 0x50))) := by
  safe_imulR64M64_read8_none_none (imulR64M64Effect 0x1091d2 6 9 (.sib 4 none 0 (.d8 0x50))) (.operand (.sib 4 none 0 (.d8 0x50)) (0x1091d2 + BitVec.ofNat 64 6))

theorem row1091d8 : ScalarRow table 0x1091d8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091d8 0 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091d8 0 9)

theorem row1091db : ScalarRow table 0x1091db (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x30)) (0x1091db + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1091db 5 (.sib 4 none 0 (.d8 0x30))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1091db 5 (.sib 4 none 0 (.d8 0x30))) (.operand (.sib 4 none 0 (.d8 0x30)) (0x1091db + BitVec.ofNat 64 5))

theorem row1091e0 : ScalarRow table 0x1091e0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091e0 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091e0 8 0)

theorem row1091e3 : ScalarRow table 0x1091e3 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091e3 13 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091e3 13 2)

theorem row1091e6 : ScalarRow table 0x1091e6 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1091e6 11 10) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1091e6 11 10)

theorem row1091e9 : ScalarRow table 0x1091e9 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1091e9 8 6)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1091e9 8 6))

theorem row1091ec : ScalarRow table 0x1091ec (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1091ec 13 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1091ec 13 0x0))

theorem row1091f0 : ScalarRow table 0x1091f0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091f0 0 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091f0 0 9)

theorem row1091f3 : ScalarRow table 0x1091f3 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x1091f3 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x1091f3 5 (.sib 4 none 0 (.d8 0x20))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1091f3 5 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x1091f3 + BitVec.ofNat 64 5))

theorem row1091f8 : ScalarRow table 0x1091f8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091f8 5 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091f8 5 2)

theorem row1091fb : ScalarRow table 0x1091fb (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091fb 6 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091fb 6 0)

theorem row1091fe : ScalarRow table 0x1091fe (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1091fe 0 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1091fe 0 12)

theorem row109201 : ScalarRow table 0x109201 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x109201 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x109201 5 (.sib 4 none 0 (.d8 0x10))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x109201 5 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x109201 + BitVec.ofNat 64 5))

theorem row109206 : ScalarRow table 0x109206 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109206 3 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109206 3 0)

theorem row109209 : ScalarRow table 0x109209 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109209 10 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109209 10 2)

theorem row10920c : ScalarRow table 0x10920c (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10920c 5 8) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10920c 5 8)

theorem row10920f : ScalarRow table 0x10920f (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10920f 13 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10920f 13 0x0))

theorem row109213 : ScalarRow table 0x109213 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109213 6 11) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109213 6 11)

theorem row109216 : ScalarRow table 0x109216 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109216 5 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109216 5 0x0))


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
