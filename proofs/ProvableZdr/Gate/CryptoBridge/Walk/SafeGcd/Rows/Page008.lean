-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1114b4 : ScalarRow table 0x1114b4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1114b4 2 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1114b4 2 1)

theorem row1114b7 : ScalarRow table 0x1114b7 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1114b7 2 14) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1114b7 2 14)

theorem row1114ba : ScalarRow table 0x1114ba (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1114ba 1) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1114ba 1)

theorem row1114bd : ScalarRow table 0x1114bd (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1114bd 6 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1114bd 6 14)

theorem row1114c0 : ScalarRow table 0x1114c0 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1114c0 6 1) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1114c0 6 1)

theorem row1114c3 : ScalarRow table 0x1114c3 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1114c3 1 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1114c3 1 14)

theorem row1114c6 : ScalarRow table 0x1114c6 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x1114c6 4 3 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x1114c6 4 3 63)

theorem row1114ca : ScalarRow table 0x1114ca (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1114ca 3 2) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1114ca 3 2)

theorem row1114cd : ScalarRow table 0x1114cd (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1114cd 1 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1114cd 1 3)

theorem row1114d0 : ScalarRow table 0x1114d0 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1114d0 1 6) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1114d0 1 6)

theorem row1114d3 : ScalarRow table 0x1114d3 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1114d3 4 1 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1114d3 4 1 63)

theorem row1114d7 : ScalarRow table 0x1114d7 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x1114d7 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1114d7 1 (.sib 4 none 0 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1114d7 1 (.sib 4 none 0 .none))

theorem row1114db : ScalarRow table 0x1114db (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1114db 1 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1114db 1 4)

theorem row1114de : ScalarRow table 0x1114de (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1114de + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1114de 5 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1114de 5 1 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1114de + BitVec.ofNat 64 5))

theorem row1114e3 : ScalarRow table 0x1114e3 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x1114e3 3 1 0x1) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x1114e3 3 1 0x1)

theorem row1114e6 : ScalarRow table 0x1114e6 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x1114e6 + BitVec.ofNat 64 5)) 8) .none .zero (cmpMImm8Effect 0x1114e6 5 64 (.sib 4 none 0 .none) 0x0) := by
  safe_cmpMImm8_read8_none_zero (cmpMImm8Effect 0x1114e6 5 64 (.sib 4 none 0 .none) 0x0) (.operand (.sib 4 none 0 .none) (0x1114e6 + BitVec.ofNat 64 5))

theorem row1114eb : ScalarRow table 0x1114eb (Window.mk .plain .stack 0) .zero .zero (movzxR32R8Effect 0x1114eb 3 1 1) := by
  safe_movzxR32R8_plain0_zero_zero (movzxR32R8Effect 0x1114eb 3 1 1)

theorem row1114ee : ScalarRow table 0x1114ee (Window.mk .plain .stack 0) .zero .zero (movR32Imm32Effect 0x1114ee 6 13 0x0) := by
  safe_movR32Imm32_plain0_zero_zero (movR32Imm32Effect 0x1114ee 6 13 0x0)

theorem row1114f4 : ScalarRow table 0x1114f4 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 4) (cmovR32R32Effect 0x1114f4 4 1 13)) := by
  safe_cmovR32R32_plain0_zero_none (atFlags (condHolds 4) (cmovR32R32Effect 0x1114f4 4 1 13))

theorem row1114f8 : ScalarRow table 0x1114f8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1114f8 12 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1114f8 12 0)

theorem row1114fb : ScalarRow table 0x1114fb (Window.mk .plain .stack 0) .none .carry (negR64Effect 0x1114fb 12) := by
  safe_negR64_plain0_none_carry (negR64Effect 0x1114fb 12)

theorem row1114fe : ScalarRow table 0x1114fe (Window.mk .plain .stack 0) .carry .carry (movR32Imm32Effect 0x1114fe 6 14 0x0) := by
  safe_movR32Imm32_plain0_carry_carry (movR32Imm32Effect 0x1114fe 6 14 0x0)

theorem row111504 : ScalarRow table 0x111504 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111504 14 8)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111504 14 8))

theorem row111507 : ScalarRow table 0x111507 (Window.mk .plain .stack 0) .carry .carry (movR32Imm32Effect 0x111507 6 11 0x0) := by
  safe_movR32Imm32_plain0_carry_carry (movR32Imm32Effect 0x111507 6 11 0x0)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
