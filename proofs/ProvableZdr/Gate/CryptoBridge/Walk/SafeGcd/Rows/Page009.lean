-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row11150d : ScalarRow table 0x11150d (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11150d 11 9)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11150d 11 9))

theorem row111510 : ScalarRow table 0x111510 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111510 13 10)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111510 13 10))

theorem row111513 : ScalarRow table 0x111513 (Window.mk .plain .stack 0) .carry .carry (movR64R64Effect 0x111513 6 3) := by
  safe_movR64R64_plain0_carry_carry (movR64R64Effect 0x111513 6 3)

theorem row111516 : ScalarRow table 0x111516 (Window.mk .plain .stack 0) .carry .carry (notR64Effect 0x111516 6) := by
  safe_notR64_plain0_carry_carry (notR64Effect 0x111516 6)

theorem row111519 : ScalarRow table 0x111519 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111519 + BitVec.ofNat 64 4)) 1) .carry .none (atFlags (condHolds 3) (setccM8Effect 0x111519 4 (.sib 4 none 0 .none))) := by
  safe_setccM8_write1_carry_none (atFlags (condHolds 3) (setccM8Effect 0x111519 4 (.sib 4 none 0 .none)))

theorem row11151d : ScalarRow table 0x11151d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11151d 2 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11151d 2 4)

theorem row111520 : ScalarRow table 0x111520 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111520 + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x111520 4 2 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111520 4 2 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111520 + BitVec.ofNat 64 4))

theorem row111524 : ScalarRow table 0x111524 (Window.mk .plain .stack 0) .none .none (andR32Imm8Effect 0x111524 3 2 0x1) := by
  safe_andR32Imm8_plain0_none_none (andR32Imm8Effect 0x111524 3 2 0x1)

theorem row111527 : ScalarRow table 0x111527 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x111527 2 6) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x111527 2 6)

theorem row11152a : ScalarRow table 0x11152a (Window.mk .write (.operand (.sib 4 none 0 .none) (0x11152a + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x11152a 3 1 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x11152a 3 1 (.sib 4 none 0 .none))

theorem row11152d : ScalarRow table 0x11152d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11152d 15 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11152d 15 4)

theorem row111530 : ScalarRow table 0x111530 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111530 12 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111530 12 0)

theorem row111533 : ScalarRow table 0x111533 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111533 + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x111533 4 6 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111533 4 6 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111533 + BitVec.ofNat 64 4))

theorem row111537 : ScalarRow table 0x111537 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111537 6) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111537 6)

theorem row11153a : ScalarRow table 0x11153a (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11153a 6 12) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11153a 6 12)

theorem row11153d : ScalarRow table 0x11153d (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11153d 6 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11153d 6 0)

theorem row111540 : ScalarRow table 0x111540 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111540 + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x111540 3 1 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111540 3 1 (.sib 4 none 0 .none))

theorem row111543 : ScalarRow table 0x111543 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111543 + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x111543 4 0 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111543 4 0 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111543 + BitVec.ofNat 64 4))

theorem row111547 : ScalarRow table 0x111547 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111547 14 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111547 14 8)

theorem row11154a : ScalarRow table 0x11154a (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11154a 0) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11154a 0)

theorem row11154d : ScalarRow table 0x11154d (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11154d 0 14) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11154d 0 14)

theorem row111550 : ScalarRow table 0x111550 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111550 0 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111550 0 8)

theorem row111553 : ScalarRow table 0x111553 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111553 + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x111553 3 1 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111553 3 1 (.sib 4 none 0 .none))

theorem row111556 : ScalarRow table 0x111556 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111556 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111556 5 8 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111556 5 8 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111556 + BitVec.ofNat 64 5))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
