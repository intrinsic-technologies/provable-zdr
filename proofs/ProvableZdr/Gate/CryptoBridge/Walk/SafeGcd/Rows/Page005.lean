-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1113c4 : ScalarRow table 0x1113c4 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x1113c4 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1113c4 5 15 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1113c4 5 15 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x1113c4 + BitVec.ofNat 64 5))

theorem row1113c9 : ScalarRow table 0x1113c9 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1113c9 15) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1113c9 15)

theorem row1113cc : ScalarRow table 0x1113cc (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1113cc 15 2) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1113cc 15 2)

theorem row1113cf : ScalarRow table 0x1113cf (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1113cf 15 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1113cf 15 0)

theorem row1113d2 : ScalarRow table 0x1113d2 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x1113d2 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x1113d2 4 11 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1113d2 4 11 (.sib 4 none 0 .none))

theorem row1113d6 : ScalarRow table 0x1113d6 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1113d6 0 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1113d6 0 4)

theorem row1113d9 : ScalarRow table 0x1113d9 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1113d9 0 10) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1113d9 0 10)

theorem row1113dc : ScalarRow table 0x1113dc (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1113dc 0 6) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1113dc 0 6)

theorem row1113df : ScalarRow table 0x1113df (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1113df 10) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1113df 10)

theorem row1113e2 : ScalarRow table 0x1113e2 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1113e2 2 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1113e2 2 6)

theorem row1113e5 : ScalarRow table 0x1113e5 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1113e5 2 10) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1113e5 2 10)

theorem row1113e8 : ScalarRow table 0x1113e8 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1113e8 10 6) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1113e8 10 6)

theorem row1113eb : ScalarRow table 0x1113eb (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1113eb 10 0) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1113eb 10 0)

theorem row1113ee : ScalarRow table 0x1113ee (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1113ee 10 2) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1113ee 10 2)

theorem row1113f1 : ScalarRow table 0x1113f1 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1113f1 4 10 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1113f1 4 10 63)

theorem row1113f5 : ScalarRow table 0x1113f5 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x1113f5 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1113f5 5 14 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1113f5 5 14 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x1113f5 + BitVec.ofNat 64 5))

theorem row1113fa : ScalarRow table 0x1113fa (Window.mk .write (.operand (.sib 4 none 0 .none) (0x1113fa + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1113fa 10 (.sib 4 none 0 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1113fa 10 (.sib 4 none 0 .none))

theorem row1113fe : ScalarRow table 0x1113fe (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1113fe 11 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1113fe 11 4)

theorem row111401 : ScalarRow table 0x111401 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x111401 3 8 8) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x111401 3 8 8)

theorem row111404 : ScalarRow table 0x111404 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111404 + BitVec.ofNat 64 4)) 8) .none .none (subR64M64Effect 0x111404 8 (.sib 4 none 0 .none)) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x111404 8 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111404 + BitVec.ofNat 64 4))

theorem row111408 : ScalarRow table 0x111408 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111408 2 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111408 2 9)

theorem row11140b : ScalarRow table 0x11140b (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x11140b 2 13) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x11140b 2 13)

theorem row11140e : ScalarRow table 0x11140e (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x11140e 4 8 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x11140e 4 8 63)

theorem row111412 : ScalarRow table 0x111412 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x111412 8 2) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x111412 8 2)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
