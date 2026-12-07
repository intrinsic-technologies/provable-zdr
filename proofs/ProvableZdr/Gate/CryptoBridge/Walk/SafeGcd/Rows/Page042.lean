-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1126fe : ScalarRow table 0x1126fe (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1126fe + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1126fe 3 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1126fe 3 (.sib 4 none 0 (.d8 0x8)))

theorem row112703 : ScalarRow table 0x112703 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x112703 12 (.sib 4 none 0 (.d8 0x8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x112703 12 (.sib 4 none 0 (.d8 0x8)))

theorem row112708 : ScalarRow table 0x112708 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x112708 3 14 14) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x112708 3 14 14)

theorem row11270b : ScalarRow table 0x11270b (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11270b 2 6 6) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11270b 2 6 6)

theorem row11270d : ScalarRow table 0x11270d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x11270d + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x11270d 6 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x11270d 6 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x11270d + BitVec.ofNat 64 5))

theorem row112712 : ScalarRow table 0x112712 (Window.mk .read (.operand (.base 1 (.d8 0x8)) (0x112712 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112712 3 (.base 1 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112712 3 (.base 1 (.d8 0x8))) (.operand (.base 1 (.d8 0x8)) (0x112712 + BitVec.ofNat 64 4))

theorem row112716 : ScalarRow table 0x112716 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112716 15 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112716 15 3)

theorem row112719 : ScalarRow table 0x112719 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x112719 15 9) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x112719 15 9)

theorem row11271c : ScalarRow table 0x11271c (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x11271c 4 6 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x11271c 4 6 63)

theorem row112720 : ScalarRow table 0x112720 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112720 6 15) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112720 6 15)

theorem row112723 : ScalarRow table 0x112723 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x112723 3) := by
  safe_notR64_plain0_none_none (notR64Effect 0x112723 3)

theorem row112726 : ScalarRow table 0x112726 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112726 15 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112726 15 9)

theorem row112729 : ScalarRow table 0x112729 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112729 15 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112729 15 3)

theorem row11272c : ScalarRow table 0x11272c (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11272c 3 9) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11272c 3 9)

theorem row11272f : ScalarRow table 0x11272f (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11272f 3 6) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11272f 3 6)

theorem row112732 : ScalarRow table 0x112732 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x112732 3 15) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x112732 3 15)

theorem row112735 : ScalarRow table 0x112735 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x112735 4 3 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x112735 4 3 63)

theorem row112739 : ScalarRow table 0x112739 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112739 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x112739 3 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112739 3 (.sib 4 none 0 (.d8 0x8)))

theorem row11273e : ScalarRow table 0x11273e (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11273e 2 3 3) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11273e 2 3 3)

theorem row112740 : ScalarRow table 0x112740 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112740 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x112740 3 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x112740 3 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112740 + BitVec.ofNat 64 5))

theorem row112745 : ScalarRow table 0x112745 (Window.mk .read (.operand (.base 1 (.d8 0x10)) (0x112745 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112745 15 (.base 1 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112745 15 (.base 1 (.d8 0x10))) (.operand (.base 1 (.d8 0x10)) (0x112745 + BitVec.ofNat 64 4))

theorem row112749 : ScalarRow table 0x112749 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112749 13 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112749 13 15)

theorem row11274c : ScalarRow table 0x11274c (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x11274c 13 8) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x11274c 13 8)

theorem row11274f : ScalarRow table 0x11274f (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x11274f 4 3 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x11274f 4 3 63)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
