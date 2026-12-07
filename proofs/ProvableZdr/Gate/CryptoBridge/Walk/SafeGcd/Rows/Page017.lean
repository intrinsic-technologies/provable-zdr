-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1117cd : ScalarRow table 0x1117cd (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1117cd 8 12) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1117cd 8 12)

theorem row1117d0 : ScalarRow table 0x1117d0 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1117d0 8 15) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1117d0 8 15)

theorem row1117d3 : ScalarRow table 0x1117d3 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1117d3 4 8 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1117d3 4 8 63)

theorem row1117d7 : ScalarRow table 0x1117d7 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1117d7 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1117d7 8 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1117d7 8 (.sib 4 none 0 (.d8 0x10)))

theorem row1117dc : ScalarRow table 0x1117dc (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x1117dc 3 11 11) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x1117dc 3 11 11)

theorem row1117df : ScalarRow table 0x1117df (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1117df + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x1117df 11 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x1117df 11 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1117df + BitVec.ofNat 64 5))

theorem row1117e4 : ScalarRow table 0x1117e4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1117e4 8 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1117e4 8 3)

theorem row1117e7 : ScalarRow table 0x1117e7 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1117e7 8 10) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1117e7 8 10)

theorem row1117ea : ScalarRow table 0x1117ea (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x1117ea 4 11 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x1117ea 4 11 63)

theorem row1117ee : ScalarRow table 0x1117ee (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1117ee 11 8) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1117ee 11 8)

theorem row1117f1 : ScalarRow table 0x1117f1 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1117f1 3) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1117f1 3)

theorem row1117f4 : ScalarRow table 0x1117f4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1117f4 8 10) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1117f4 8 10)

theorem row1117f7 : ScalarRow table 0x1117f7 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1117f7 8 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1117f7 8 3)

theorem row1117fa : ScalarRow table 0x1117fa (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1117fa 3 10) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1117fa 3 10)

theorem row1117fd : ScalarRow table 0x1117fd (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1117fd 3 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1117fd 3 11)

theorem row111800 : ScalarRow table 0x111800 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111800 3 8) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111800 3 8)

theorem row111803 : ScalarRow table 0x111803 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111803 4 3 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111803 4 3 63)

theorem row111807 : ScalarRow table 0x111807 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111807 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111807 3 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111807 3 (.sib 4 none 0 (.d8 0x10)))

theorem row11180c : ScalarRow table 0x11180c (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11180c 3 13 13) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11180c 3 13 13)

theorem row11180f : ScalarRow table 0x11180f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x11180f + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x11180f 13 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x11180f 13 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x11180f + BitVec.ofNat 64 5))

theorem row111814 : ScalarRow table 0x111814 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111814 8 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111814 8 7)

theorem row111817 : ScalarRow table 0x111817 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111817 8 0) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111817 8 0)

theorem row11181a : ScalarRow table 0x11181a (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x11181a 4 13 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x11181a 4 13 63)

theorem row11181e : ScalarRow table 0x11181e (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x11181e 13 8) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x11181e 13 8)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
