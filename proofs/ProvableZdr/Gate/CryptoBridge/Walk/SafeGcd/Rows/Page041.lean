-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row11217e : ScalarRow table 0x11217e (Window.mk .read .stack 8) .none .none (popR64Effect 0x11217e 2 15) := by
  safe_popR64_read8_none_none (popR64Effect 0x11217e 2 15) .stack

theorem row112180 : ScalarRow table 0x112180 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112180 1 5) := by
  safe_popR64_read8_none_none (popR64Effect 0x112180 1 5) .stack

theorem row112181 : ScalarRow table 0x112181 (Window.mk .ret .stack 8) .none .none (retEffect) := by
  safe_ret_ret8_none_none (retEffect) .stack

theorem row1126c0 : ScalarRow table 0x1126c0 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1126c0 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1126c0 2 15)

theorem row1126c2 : ScalarRow table 0x1126c2 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1126c2 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1126c2 2 14)

theorem row1126c4 : ScalarRow table 0x1126c4 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1126c4 2 13) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1126c4 2 13)

theorem row1126c6 : ScalarRow table 0x1126c6 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1126c6 2 12) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1126c6 2 12)

theorem row1126c8 : ScalarRow table 0x1126c8 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1126c8 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1126c8 1 3)

theorem row1126c9 : ScalarRow table 0x1126c9 (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x1126c9 4 0x10) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x1126c9 4 0x10)

theorem row1126cd : ScalarRow table 0x1126cd (Window.mk .read (.operand (.base 6 .none) (0x1126cd + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x1126cd 10 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1126cd 10 (.base 6 .none)) (.operand (.base 6 .none) (0x1126cd + BitVec.ofNat 64 3))

theorem row1126d0 : ScalarRow table 0x1126d0 (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x1126d0 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x1126d0 9 (.base 6 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1126d0 9 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x1126d0 + BitVec.ofNat 64 4))

theorem row1126d4 : ScalarRow table 0x1126d4 (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x1126d4 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x1126d4 8 (.base 6 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1126d4 8 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x1126d4 + BitVec.ofNat 64 4))

theorem row1126d8 : ScalarRow table 0x1126d8 (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x1126d8 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x1126d8 0 (.base 6 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1126d8 0 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x1126d8 + BitVec.ofNat 64 4))

theorem row1126dc : ScalarRow table 0x1126dc (Window.mk .read (.operand (.base 1 .none) (0x1126dc + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x1126dc 3 (.base 1 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1126dc 3 (.base 1 .none)) (.operand (.base 1 .none) (0x1126dc + BitVec.ofNat 64 3))

theorem row1126df : ScalarRow table 0x1126df (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1126df 11 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1126df 11 3)

theorem row1126e2 : ScalarRow table 0x1126e2 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1126e2 11 10) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1126e2 11 10)

theorem row1126e5 : ScalarRow table 0x1126e5 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1126e5 3) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1126e5 3)

theorem row1126e8 : ScalarRow table 0x1126e8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1126e8 14 10) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1126e8 14 10)

theorem row1126eb : ScalarRow table 0x1126eb (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1126eb 14 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1126eb 14 3)

theorem row1126ee : ScalarRow table 0x1126ee (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1126ee 3 10) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1126ee 3 10)

theorem row1126f1 : ScalarRow table 0x1126f1 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1126f1 3 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1126f1 3 11)

theorem row1126f4 : ScalarRow table 0x1126f4 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1126f4 3 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1126f4 3 14)

theorem row1126f7 : ScalarRow table 0x1126f7 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1126f7 4 3 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1126f7 4 3 63)

theorem row1126fb : ScalarRow table 0x1126fb (Window.mk .read (.operand (.base 6 (.d8 0x20)) (0x1126fb + BitVec.ofNat 64 3)) 1) .none .none (xorR8M8Effect 0x1126fb 3 2 (.base 6 (.d8 0x20))) := by
  safe_xorR8M8_read1_none_none (xorR8M8Effect 0x1126fb 3 2 (.base 6 (.d8 0x20))) (.operand (.base 6 (.d8 0x20)) (0x1126fb + BitVec.ofNat 64 3))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
