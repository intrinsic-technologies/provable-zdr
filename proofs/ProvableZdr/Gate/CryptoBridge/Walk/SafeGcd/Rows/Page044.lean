-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1127a3 : ScalarRow table 0x1127a3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1127a3 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1127a3 1 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1127a3 1 (.sib 4 none 0 (.d8 0x8)))

theorem row1127a8 : ScalarRow table 0x1127a8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1127a8 1 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1127a8 1 9)

theorem row1127ab : ScalarRow table 0x1127ab (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1127ab 1 10) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1127ab 1 10)

theorem row1127ae : ScalarRow table 0x1127ae (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1127ae 1 8) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1127ae 1 8)

theorem row1127b1 : ScalarRow table 0x1127b1 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x1127b1 3 2 0x1) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x1127b1 3 2 0x1)

theorem row1127b4 : ScalarRow table 0x1127b4 (Window.mk .plain .stack 0) .none .zero (orR64R64Effect 0x1127b4 1 0) := by
  safe_orR64R64_plain0_none_zero (orR64R64Effect 0x1127b4 1 0)

theorem row1127b7 : ScalarRow table 0x1127b7 (Window.mk .plain .stack 0) .zero .zero (movzxR32R8Effect 0x1127b7 3 2 2) := by
  safe_movzxR32R8_plain0_zero_zero (movzxR32R8Effect 0x1127b7 3 2 2)

theorem row1127ba : ScalarRow table 0x1127ba (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 4) (cmovR32R32Effect 0x1127ba 4 2 14)) := by
  safe_cmovR32R32_plain0_zero_none (atFlags (condHolds 4) (cmovR32R32Effect 0x1127ba 4 2 14))

theorem row1127be : ScalarRow table 0x1127be (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127be + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x1127be 4 2 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1127be 4 2 (.sib 4 none 0 (.d8 0x7)))

theorem row1127c2 : ScalarRow table 0x1127c2 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1127c2 14 (.sib 4 none 0 (.d8 0x7))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1127c2 14 (.sib 4 none 0 (.d8 0x7)))

theorem row1127c7 : ScalarRow table 0x1127c7 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127c7 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1127c7 5 1 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1127c7 5 1 (.sib 4 none 0 (.d8 0x7))) (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127c7 + BitVec.ofNat 64 5))

theorem row1127cc : ScalarRow table 0x1127cc (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1127cc 11 10) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1127cc 11 10)

theorem row1127cf : ScalarRow table 0x1127cf (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1127cf 1) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1127cf 1)

theorem row1127d2 : ScalarRow table 0x1127d2 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1127d2 1 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1127d2 1 11)

theorem row1127d5 : ScalarRow table 0x1127d5 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1127d5 1 10) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1127d5 1 10)

theorem row1127d8 : ScalarRow table 0x1127d8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127d8 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x1127d8 4 2 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1127d8 4 2 (.sib 4 none 0 (.d8 0x7)))

theorem row1127dc : ScalarRow table 0x1127dc (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127dc + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x1127dc 6 10 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1127dc 6 10 (.sib 4 none 0 (.d8 0x7))) (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127dc + BitVec.ofNat 64 6))

theorem row1127e2 : ScalarRow table 0x1127e2 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1127e2 6 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1127e2 6 9)

theorem row1127e5 : ScalarRow table 0x1127e5 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1127e5 10) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1127e5 10)

theorem row1127e8 : ScalarRow table 0x1127e8 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1127e8 10 6) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1127e8 10 6)

theorem row1127eb : ScalarRow table 0x1127eb (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1127eb 10 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1127eb 10 9)

theorem row1127ee : ScalarRow table 0x1127ee (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127ee + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x1127ee 4 2 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1127ee 4 2 (.sib 4 none 0 (.d8 0x7)))

theorem row1127f2 : ScalarRow table 0x1127f2 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127f2 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1127f2 5 6 (.sib 4 none 0 (.d8 0x7))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1127f2 5 6 (.sib 4 none 0 (.d8 0x7))) (.operand (.sib 4 none 0 (.d8 0x7)) (0x1127f2 + BitVec.ofNat 64 5))

theorem row1127f7 : ScalarRow table 0x1127f7 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1127f7 3 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1127f7 3 8)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
