-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111776 : ScalarRow table 0x111776 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111776 5 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111776 5 6)

theorem row111779 : ScalarRow table 0x111779 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111779 5 14) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111779 5 14)

theorem row11177c : ScalarRow table 0x11177c (Window.mk .plain .stack 0) .none .none (notR64Effect 0x11177c 6) := by
  safe_notR64_plain0_none_none (notR64Effect 0x11177c 6)

theorem row11177f : ScalarRow table 0x11177f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11177f 15 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11177f 15 14)

theorem row111782 : ScalarRow table 0x111782 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111782 15 6) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111782 15 6)

theorem row111785 : ScalarRow table 0x111785 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111785 6 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111785 6 14)

theorem row111788 : ScalarRow table 0x111788 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x30)) (0x111788 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111788 14 (.sib 4 none 0 (.d8 0x30))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111788 14 (.sib 4 none 0 (.d8 0x30))) (.operand (.sib 4 none 0 (.d8 0x30)) (0x111788 + BitVec.ofNat 64 5))

theorem row11178d : ScalarRow table 0x11178d (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11178d 6 5) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11178d 6 5)

theorem row111790 : ScalarRow table 0x111790 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111790 6 15) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111790 6 15)

theorem row111793 : ScalarRow table 0x111793 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x38)) (0x111793 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x111793 6 9 (.sib 4 none 0 (.d8 0x38))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111793 6 9 (.sib 4 none 0 (.d8 0x38))) (.operand (.sib 4 none 0 (.d8 0x38)) (0x111793 + BitVec.ofNat 64 6))

theorem row111799 : ScalarRow table 0x111799 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xf)) (0x111799 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x111799 5 9 (.sib 4 none 0 (.d8 0xf))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111799 5 9 (.sib 4 none 0 (.d8 0xf)))

theorem row11179e : ScalarRow table 0x11179e (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x11179e 4 6 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x11179e 4 6 63)

theorem row1117a2 : ScalarRow table 0x1117a2 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1117a2 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1117a2 6 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1117a2 6 (.sib 4 none 0 (.d8 0x10)))

theorem row1117a7 : ScalarRow table 0x1117a7 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1117a7 6 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1117a7 6 (.sib 4 none 0 (.d8 0x10)))

theorem row1117ac : ScalarRow table 0x1117ac (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x1117ac 3 12 12) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x1117ac 3 12 12)

theorem row1117af : ScalarRow table 0x1117af (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1117af + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x1117af 12 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x1117af 12 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1117af + BitVec.ofNat 64 5))

theorem row1117b4 : ScalarRow table 0x1117b4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1117b4 15 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1117b4 15 8)

theorem row1117b7 : ScalarRow table 0x1117b7 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1117b7 15 11) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1117b7 15 11)

theorem row1117ba : ScalarRow table 0x1117ba (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x1117ba 4 12 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x1117ba 4 12 63)

theorem row1117be : ScalarRow table 0x1117be (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1117be 12 15) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1117be 12 15)

theorem row1117c1 : ScalarRow table 0x1117c1 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1117c1 8) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1117c1 8)

theorem row1117c4 : ScalarRow table 0x1117c4 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1117c4 15 11) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1117c4 15 11)

theorem row1117c7 : ScalarRow table 0x1117c7 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1117c7 15 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1117c7 15 8)

theorem row1117ca : ScalarRow table 0x1117ca (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1117ca 8 11) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1117ca 8 11)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
