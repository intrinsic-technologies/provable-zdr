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
theorem row1094da : ScalarRow table 0x1094da (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1094da 1 6) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1094da 1 6)

theorem row1094dd : ScalarRow table 0x1094dd (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1094dd 1 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1094dd 1 9)

theorem row1094e0 : ScalarRow table 0x1094e0 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094e0 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1094e0 5 5 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1094e0 5 5 (.sib 4 none 0 (.d8 0x8)))

theorem row1094e5 : ScalarRow table 0x1094e5 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094e5 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1094e5 5 6 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1094e5 5 6 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094e5 + BitVec.ofNat 64 5))

theorem row1094ea : ScalarRow table 0x1094ea (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1094ea 0 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1094ea 0 11)

theorem row1094ed : ScalarRow table 0x1094ed (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1094ed 6) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1094ed 6)

theorem row1094f0 : ScalarRow table 0x1094f0 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1094f0 6 0) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1094f0 6 0)

theorem row1094f3 : ScalarRow table 0x1094f3 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1094f3 6 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1094f3 6 11)

theorem row1094f6 : ScalarRow table 0x1094f6 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094f6 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1094f6 5 5 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1094f6 5 5 (.sib 4 none 0 (.d8 0x8)))

theorem row1094fb : ScalarRow table 0x1094fb (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094fb + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1094fb 5 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1094fb 5 0 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1094fb + BitVec.ofNat 64 5))

theorem row109500 : ScalarRow table 0x109500 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x109500 2 14) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x109500 2 14)

theorem row109503 : ScalarRow table 0x109503 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x109503 0) := by
  safe_negR64_plain0_none_none (negR64Effect 0x109503 0)

theorem row109506 : ScalarRow table 0x109506 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x109506 0 2) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x109506 0 2)

theorem row109509 : ScalarRow table 0x109509 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x109509 0 14) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x109509 0 14)

theorem row10950c : ScalarRow table 0x10950c (Window.mk .write (.operand (.base 7 .none) (0x10950c + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x10950c 10 (.base 7 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x10950c 10 (.base 7 .none))

theorem row10950f : ScalarRow table 0x10950f (Window.mk .write (.operand (.base 7 (.d8 0x8)) (0x10950f + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x10950f 1 (.base 7 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x10950f 1 (.base 7 (.d8 0x8)))

theorem row109513 : ScalarRow table 0x109513 (Window.mk .write (.operand (.base 7 (.d8 0x10)) (0x109513 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x109513 6 (.base 7 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109513 6 (.base 7 (.d8 0x10)))

theorem row109517 : ScalarRow table 0x109517 (Window.mk .write (.operand (.base 7 (.d8 0x18)) (0x109517 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x109517 0 (.base 7 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109517 0 (.base 7 (.d8 0x18)))

theorem row10951b : ScalarRow table 0x10951b (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10951b 0 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10951b 0 7)

theorem row10951e : ScalarRow table 0x10951e (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x10951e 4 0x70) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x10951e 4 0x70)

theorem row109522 : ScalarRow table 0x109522 (Window.mk .read .stack 8) .none .none (popR64Effect 0x109522 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x109522 1 3) .stack

theorem row109523 : ScalarRow table 0x109523 (Window.mk .read .stack 8) .none .none (popR64Effect 0x109523 2 12) := by
  safe_popR64_read8_none_none (popR64Effect 0x109523 2 12) .stack

theorem row109525 : ScalarRow table 0x109525 (Window.mk .read .stack 8) .none .none (popR64Effect 0x109525 2 13) := by
  safe_popR64_read8_none_none (popR64Effect 0x109525 2 13) .stack

theorem row109527 : ScalarRow table 0x109527 (Window.mk .read .stack 8) .none .none (popR64Effect 0x109527 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x109527 2 14) .stack


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
