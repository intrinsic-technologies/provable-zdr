-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111415 : ScalarRow table 0x111415 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x111415 9) := by
  safe_notR64_plain0_none_none (notR64Effect 0x111415 9)

theorem row111418 : ScalarRow table 0x111418 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111418 2 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111418 2 13)

theorem row11141b : ScalarRow table 0x11141b (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11141b 2 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11141b 2 9)

theorem row11141e : ScalarRow table 0x11141e (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11141e 9 13) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11141e 9 13)

theorem row111421 : ScalarRow table 0x111421 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111421 9 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111421 9 8)

theorem row111424 : ScalarRow table 0x111424 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111424 9 2) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111424 9 2)

theorem row111427 : ScalarRow table 0x111427 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111427 4 9 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111427 4 9 63)

theorem row11142b : ScalarRow table 0x11142b (Window.mk .write (.operand (.sib 4 none 0 .none) (0x11142b + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x11142b 9 (.sib 4 none 0 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11142b 9 (.sib 4 none 0 .none))

theorem row11142f : ScalarRow table 0x11142f (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11142f 3 9 9) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11142f 3 9 9)

theorem row111432 : ScalarRow table 0x111432 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111432 + BitVec.ofNat 64 4)) 8) .none .none (subR64M64Effect 0x111432 9 (.sib 4 none 0 .none)) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x111432 9 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111432 + BitVec.ofNat 64 4))

theorem row111436 : ScalarRow table 0x111436 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111436 2 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111436 2 12)

theorem row111439 : ScalarRow table 0x111439 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111439 2 5) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111439 2 5)

theorem row11143c : ScalarRow table 0x11143c (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x11143c 4 9 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x11143c 4 9 63)

theorem row111440 : ScalarRow table 0x111440 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x111440 9 2) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x111440 9 2)

theorem row111443 : ScalarRow table 0x111443 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x111443 12) := by
  safe_notR64_plain0_none_none (notR64Effect 0x111443 12)

theorem row111446 : ScalarRow table 0x111446 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111446 2 5) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111446 2 5)

theorem row111449 : ScalarRow table 0x111449 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111449 2 12) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111449 2 12)

theorem row11144c : ScalarRow table 0x11144c (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11144c 12 5) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11144c 12 5)

theorem row11144f : ScalarRow table 0x11144f (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11144f 12 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11144f 12 9)

theorem row111452 : ScalarRow table 0x111452 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111452 12 2) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111452 12 2)

theorem row111455 : ScalarRow table 0x111455 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111455 4 12 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111455 4 12 63)

theorem row111459 : ScalarRow table 0x111459 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111459 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111459 12 (.sib 4 none 0 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111459 12 (.sib 4 none 0 .none))

theorem row11145d : ScalarRow table 0x11145d (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11145d 3 10 10) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11145d 3 10 10)

theorem row111460 : ScalarRow table 0x111460 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111460 + BitVec.ofNat 64 4)) 8) .none .none (subR64M64Effect 0x111460 10 (.sib 4 none 0 .none)) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x111460 10 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111460 + BitVec.ofNat 64 4))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
