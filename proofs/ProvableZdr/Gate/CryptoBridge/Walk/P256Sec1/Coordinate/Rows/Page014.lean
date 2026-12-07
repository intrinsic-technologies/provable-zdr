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
theorem row109426 : ScalarRow table 0x109426 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109426 13 5) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109426 13 5)

theorem row109429 : ScalarRow table 0x109429 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x109429 13 14) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x109429 13 14)

theorem row10942c : ScalarRow table 0x10942c (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x10942c 14 5) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x10942c 14 5)

theorem row10942f : ScalarRow table 0x10942f (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x10942f 14 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x10942f 14 11)

theorem row109432 : ScalarRow table 0x109432 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x109432 14 13) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x109432 14 13)

theorem row109435 : ScalarRow table 0x109435 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x109435 4 14 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x109435 4 14 63)

theorem row109439 : ScalarRow table 0x109439 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x109439 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x109439 14 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109439 14 (.sib 4 none 0 (.d8 0x8)))

theorem row10943e : ScalarRow table 0x10943e (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x10943e 3 14 14) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x10943e 3 14 14)

theorem row109441 : ScalarRow table 0x109441 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x109441 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x109441 14 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x109441 14 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x109441 + BitVec.ofNat 64 5))

theorem row109446 : ScalarRow table 0x109446 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109446 13 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109446 13 2)

theorem row109449 : ScalarRow table 0x109449 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x109449 13 12) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x109449 13 12)

theorem row10944c : ScalarRow table 0x10944c (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x10944c 4 14 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x10944c 4 14 63)

theorem row109450 : ScalarRow table 0x109450 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x109450 14 13) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x109450 14 13)

theorem row109453 : ScalarRow table 0x109453 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109453 13 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109453 13 2)

theorem row109456 : ScalarRow table 0x109456 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x109456 13) := by
  safe_notR64_plain0_none_none (notR64Effect 0x109456 13)

theorem row109459 : ScalarRow table 0x109459 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109459 5 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109459 5 12)

theorem row10945c : ScalarRow table 0x10945c (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x10945c 5 13) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x10945c 5 13)

theorem row10945f : ScalarRow table 0x10945f (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x10945f 13 12) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x10945f 13 12)

theorem row109462 : ScalarRow table 0x109462 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x109462 13 14) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x109462 13 14)

theorem row109465 : ScalarRow table 0x109465 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x109465 13 5) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x109465 13 5)

theorem row109468 : ScalarRow table 0x109468 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x109468 4 13 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x109468 4 13 63)

theorem row10946c : ScalarRow table 0x10946c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x10946c + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x10946c 13 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x10946c 13 (.sib 4 none 0 (.d8 0x8)))

theorem row109471 : ScalarRow table 0x109471 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x109471 3 13 13) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x109471 3 13 13)

theorem row109474 : ScalarRow table 0x109474 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x109474 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x109474 13 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x109474 13 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x109474 + BitVec.ofNat 64 5))


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
