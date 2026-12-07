-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111873 : ScalarRow table 0x111873 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x48)) (0x111873 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111873 5 (.sib 4 none 0 (.d8 0x48))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111873 5 (.sib 4 none 0 (.d8 0x48)))

theorem row111878 : ScalarRow table 0x111878 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111878 3 5) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111878 3 5)

theorem row11187b : ScalarRow table 0x11187b (Window.mk .plain .stack 0) .none .carry (negR64Effect 0x11187b 3) := by
  safe_negR64_plain0_none_carry (negR64Effect 0x11187b 3)

theorem row11187e : ScalarRow table 0x11187e (Window.mk .plain .stack 0) .carry .carry (movR32Imm32Effect 0x11187e 6 8 0x0) := by
  safe_movR32Imm32_plain0_carry_carry (movR32Imm32Effect 0x11187e 6 8 0x0)

theorem row111884 : ScalarRow table 0x111884 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111884 8 12)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111884 8 12))

theorem row111887 : ScalarRow table 0x111887 (Window.mk .plain .stack 0) .carry .carry (movR32Imm32Effect 0x111887 5 5 0x0) := by
  safe_movR32Imm32_plain0_carry_carry (movR32Imm32Effect 0x111887 5 5 0x0)

theorem row11188c : ScalarRow table 0x11188c (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11188c 5 11)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11188c 5 11))

theorem row11188f : ScalarRow table 0x11188f (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11188f 10 13)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11188f 10 13))

theorem row111892 : ScalarRow table 0x111892 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111892 + BitVec.ofNat 64 5)) 8) .carry .carry (movR64M64Effect 0x111892 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movR64M64_read8_carry_carry (movR64M64Effect 0x111892 2 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111892 + BitVec.ofNat 64 5))

theorem row111897 : ScalarRow table 0x111897 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111897 + BitVec.ofNat 64 5)) 1) .carry .none (atFlags (condHolds 3) (setccM8Effect 0x111897 5 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_setccM8_write1_carry_none (atFlags (condHolds 3) (setccM8Effect 0x111897 5 (.sib 4 none 0 (.d8 0x10))))

theorem row11189c : ScalarRow table 0x11189c (Window.mk .plain .stack 0) .none .zero (testR64R64Effect 0x11189c 2 2) := by
  safe_testR64R64_plain0_none_zero (testR64R64Effect 0x11189c 2 2)

theorem row11189f : ScalarRow table 0x11189f (Window.mk .plain .stack 0) .zero .zero (leaR64Effect 0x11189f 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_zero_zero (leaR64Effect 0x11189f 2 (.sib 4 none 0 (.d8 0x10)))

theorem row1118a4 : ScalarRow table 0x1118a4 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118a4 + BitVec.ofNat 64 5)) 1) .zero .zero (movzxR32M8Effect 0x1118a4 5 6 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x1118a4 5 6 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118a4 + BitVec.ofNat 64 5))

theorem row1118a9 : ScalarRow table 0x1118a9 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118a9 + BitVec.ofNat 64 5)) 1) .zero .zero (atFlags (condHolds 5) (setccM8Effect 0x1118a9 5 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_setccM8_write1_zero_zero (atFlags (condHolds 5) (setccM8Effect 0x1118a9 5 (.sib 4 none 0 (.d8 0x10))))

theorem row1118ae : ScalarRow table 0x1118ae (Window.mk .plain .stack 0) .zero .zero (leaR64Effect 0x1118ae 7 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_zero_zero (leaR64Effect 0x1118ae 7 (.sib 4 none 0 (.d8 0x10)))

theorem row1118b3 : ScalarRow table 0x1118b3 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118b3 + BitVec.ofNat 64 5)) 1) .zero .zero (movzxR32M8Effect 0x1118b3 5 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x1118b3 5 2 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118b3 + BitVec.ofNat 64 5))

theorem row1118b8 : ScalarRow table 0x1118b8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118b8 + BitVec.ofNat 64 5)) 1) .zero .zero (atFlags (condHolds 5) (setccM8Effect 0x1118b8 5 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_setccM8_write1_zero_zero (atFlags (condHolds 5) (setccM8Effect 0x1118b8 5 (.sib 4 none 0 (.d8 0x10))))

theorem row1118bd : ScalarRow table 0x1118bd (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118bd + BitVec.ofNat 64 6)) 1) .zero .zero (movzxR32M8Effect 0x1118bd 6 15 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x1118bd 6 15 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118bd + BitVec.ofNat 64 6))

theorem row1118c3 : ScalarRow table 0x1118c3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118c3 + BitVec.ofNat 64 5)) 1) .zero .zero (atFlags (condHolds 5) (setccM8Effect 0x1118c3 5 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_setccM8_write1_zero_zero (atFlags (condHolds 5) (setccM8Effect 0x1118c3 5 (.sib 4 none 0 (.d8 0x10))))

theorem row1118c8 : ScalarRow table 0x1118c8 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118c8 + BitVec.ofNat 64 6)) 1) .zero .zero (movzxR32M8Effect 0x1118c8 6 14 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x1118c8 6 14 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118c8 + BitVec.ofNat 64 6))

theorem row1118ce : ScalarRow table 0x1118ce (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118ce + BitVec.ofNat 64 5)) 1) .zero .zero (atFlags (condHolds 5) (setccM8Effect 0x1118ce 5 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_setccM8_write1_zero_zero (atFlags (condHolds 5) (setccM8Effect 0x1118ce 5 (.sib 4 none 0 (.d8 0x10))))

theorem row1118d3 : ScalarRow table 0x1118d3 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118d3 + BitVec.ofNat 64 5)) 1) .zero .zero (movzxR32M8Effect 0x1118d3 5 7 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x1118d3 5 7 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118d3 + BitVec.ofNat 64 5))

theorem row1118d8 : ScalarRow table 0x1118d8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1118d8 + BitVec.ofNat 64 5)) 1) .zero .zero (atFlags (condHolds 5) (setccM8Effect 0x1118d8 5 (.sib 4 none 0 (.d8 0x10)))) := by
  safe_setccM8_write1_zero_zero (atFlags (condHolds 5) (setccM8Effect 0x1118d8 5 (.sib 4 none 0 (.d8 0x10))))

theorem row1118dd : ScalarRow table 0x1118dd (Window.mk .plain .stack 0) .zero .zero (leaR64Effect 0x1118dd 9 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_zero_zero (leaR64Effect 0x1118dd 9 (.sib 4 none 0 (.d8 0x10)))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
