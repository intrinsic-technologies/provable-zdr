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
theorem row1093d1 : ScalarRow table 0x1093d1 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1093d1 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x1093d1 9 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x1093d1 9 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1093d1 + BitVec.ofNat 64 5))

theorem row1093d6 : ScalarRow table 0x1093d6 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1093d6 11 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1093d6 11 6)

theorem row1093d9 : ScalarRow table 0x1093d9 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x30)) (0x1093d9 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x1093d9 13 (.sib 4 none 0 (.d8 0x30))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1093d9 13 (.sib 4 none 0 (.d8 0x30))) (.operand (.sib 4 none 0 (.d8 0x30)) (0x1093d9 + BitVec.ofNat 64 5))

theorem row1093de : ScalarRow table 0x1093de (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1093de 11 13) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1093de 11 13)

theorem row1093e1 : ScalarRow table 0x1093e1 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x1093e1 4 9 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x1093e1 4 9 63)

theorem row1093e5 : ScalarRow table 0x1093e5 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1093e5 9 11) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1093e5 9 11)

theorem row1093e8 : ScalarRow table 0x1093e8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1093e8 11 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1093e8 11 6)

theorem row1093eb : ScalarRow table 0x1093eb (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1093eb 11) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1093eb 11)

theorem row1093ee : ScalarRow table 0x1093ee (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1093ee 14 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1093ee 14 13)

theorem row1093f1 : ScalarRow table 0x1093f1 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1093f1 14 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1093f1 14 11)

theorem row1093f4 : ScalarRow table 0x1093f4 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1093f4 11 13) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1093f4 11 13)

theorem row1093f7 : ScalarRow table 0x1093f7 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1093f7 11 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1093f7 11 9)

theorem row1093fa : ScalarRow table 0x1093fa (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1093fa 11 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1093fa 11 14)

theorem row1093fd : ScalarRow table 0x1093fd (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1093fd 4 11 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1093fd 4 11 63)

theorem row109401 : ScalarRow table 0x109401 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x109401 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x109401 11 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109401 11 (.sib 4 none 0 (.d8 0x8)))

theorem row109406 : ScalarRow table 0x109406 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x109406 3 11 11) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x109406 3 11 11)

theorem row109409 : ScalarRow table 0x109409 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x109409 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x109409 11 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x109409 11 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x109409 + BitVec.ofNat 64 5))

theorem row10940e : ScalarRow table 0x10940e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10940e 14 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10940e 14 0)

theorem row109411 : ScalarRow table 0x109411 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x109411 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x109411 5 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x109411 5 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x109411 + BitVec.ofNat 64 5))

theorem row109416 : ScalarRow table 0x109416 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x109416 14 5) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x109416 14 5)

theorem row109419 : ScalarRow table 0x109419 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x109419 4 11 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x109419 4 11 63)

theorem row10941d : ScalarRow table 0x10941d (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x10941d 11 14) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x10941d 11 14)

theorem row109420 : ScalarRow table 0x109420 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109420 14 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109420 14 0)

theorem row109423 : ScalarRow table 0x109423 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x109423 14) := by
  safe_notR64_plain0_none_none (notR64Effect 0x109423 14)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
