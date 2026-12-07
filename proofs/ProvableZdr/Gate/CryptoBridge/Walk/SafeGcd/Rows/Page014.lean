-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1116c1 : ScalarRow table 0x1116c1 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1116c1 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1116c1 2 15)

theorem row1116c3 : ScalarRow table 0x1116c3 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1116c3 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1116c3 2 14)

theorem row1116c5 : ScalarRow table 0x1116c5 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1116c5 2 13) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1116c5 2 13)

theorem row1116c7 : ScalarRow table 0x1116c7 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1116c7 2 12) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1116c7 2 12)

theorem row1116c9 : ScalarRow table 0x1116c9 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1116c9 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1116c9 1 3)

theorem row1116ca : ScalarRow table 0x1116ca (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x1116ca 4 0x78) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x1116ca 4 0x78)

theorem row1116ce : ScalarRow table 0x1116ce (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x1116ce 3 5 9) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x1116ce 3 5 9)

theorem row1116d1 : ScalarRow table 0x1116d1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1116d1 3 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1116d1 3 7)

theorem row1116d4 : ScalarRow table 0x1116d4 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1116d4 7 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1116d4 7 (.sib 4 none 0 (.d8 0x10)))

theorem row1116d9 : ScalarRow table 0x1116d9 (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x111220) 0x1116de) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x111220) 0x1116de)

theorem row1116de : ScalarRow table 0x1116de (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x1116de 5 1 0x40) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x1116de 5 1 0x40)

theorem row1116e3 : ScalarRow table 0x1116e3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x44)) (0x1116e3 + BitVec.ofNat 64 4)) 4) .none .none (movM32R32LowEffect 0x1116e3 5 (.sib 4 none 0 (.d8 0x44))) := by
  safe_movM32R32Low_write4_none_none (movM32R32LowEffect 0x1116e3 5 (.sib 4 none 0 (.d8 0x44)))

theorem row1116e7 : ScalarRow table 0x1116e7 (Window.mk .plain .stack 0) .none .none (subR32R32Effect 0x1116e7 2 1 5) := by
  safe_subR32R32_plain0_none_none (subR32R32Effect 0x1116e7 2 1 5)

theorem row1116e9 : ScalarRow table 0x1116e9 (Window.mk .plain .stack 0) .none .carry (cmpR32Imm8Effect 0x1116e9 3 1 0x40) := by
  safe_cmpR32Imm8_plain0_none_carry (cmpR32Imm8Effect 0x1116e9 3 1 0x40)

theorem row1116ec : ScalarRow table 0x1116ec (Window.mk .plain .stack 0) .carry .none (jccEffect 0x1116ec 6 3 ((0x447 : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_carry_none (jccEffect 0x1116ec 6 3 ((0x447 : BitVec 32).signExtend 64))

theorem row1116f2 : ScalarRow table 0x1116f2 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x70)) (0x1116f2 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1116f2 3 (.sib 4 none 0 (.d8 0x70))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1116f2 3 (.sib 4 none 0 (.d8 0x70)))

theorem row1116f7 : ScalarRow table 0x1116f7 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0xb0)) (0x1116f7 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x1116f7 7 (.sib 4 none 0 (.d32 0xb0))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1116f7 7 (.sib 4 none 0 (.d32 0xb0))) (.operand (.sib 4 none 0 (.d32 0xb0)) (0x1116f7 + BitVec.ofNat 64 8))

theorem row1116ff : ScalarRow table 0x1116ff (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1116ff + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x1116ff 6 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1116ff 6 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1116ff + BitVec.ofNat 64 5))

theorem row111704 : ScalarRow table 0x111704 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0xb8)) (0x111704 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111704 9 (.sib 4 none 0 (.d32 0xb8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111704 9 (.sib 4 none 0 (.d32 0xb8))) (.operand (.sib 4 none 0 (.d32 0xb8)) (0x111704 + BitVec.ofNat 64 8))

theorem row11170c : ScalarRow table 0x11170c (Window.mk .plain .stack 0) .none .none (imulR64R64Effect 0x11170c 4 9 6) := by
  safe_imulR64R64_plain0_none_none (imulR64R64Effect 0x11170c 4 9 6)

theorem row111710 : ScalarRow table 0x111710 (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x111710 3 9) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x111710 3 9)

theorem row111713 : ScalarRow table 0x111713 (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x111713 3 9) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x111713 3 9)

theorem row111716 : ScalarRow table 0x111716 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x111716 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111716 8 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111716 8 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x111716 + BitVec.ofNat 64 5))

theorem row11171b : ScalarRow table 0x11171b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x11171b + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x11171b 3 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11171b 3 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x11171b + BitVec.ofNat 64 5))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
