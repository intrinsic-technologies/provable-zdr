-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row112108 : ScalarRow table 0x112108 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x118)) (0x112108 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x112108 0 (.sib 4 none 0 (.d32 0x118))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112108 0 (.sib 4 none 0 (.d32 0x118))) (.operand (.sib 4 none 0 (.d32 0x118)) (0x112108 + BitVec.ofNat 64 8))

theorem row112110 : ScalarRow table 0x112110 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x108)) (0x112110 + BitVec.ofNat 64 8)) 8) .none .none (orR64M64Effect 0x112110 0 (.sib 4 none 0 (.d32 0x108))) := by
  safe_orR64M64_read8_none_none (orR64M64Effect 0x112110 0 (.sib 4 none 0 (.d32 0x108))) (.operand (.sib 4 none 0 (.d32 0x108)) (0x112110 + BitVec.ofNat 64 8))

theorem row112118 : ScalarRow table 0x112118 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x100)) (0x112118 + BitVec.ofNat 64 8)) 8) .none .none (orR64M64Effect 0x112118 0 (.sib 4 none 0 (.d32 0x100))) := by
  safe_orR64M64_read8_none_none (orR64M64Effect 0x112118 0 (.sib 4 none 0 (.d32 0x100))) (.operand (.sib 4 none 0 (.d32 0x100)) (0x112118 + BitVec.ofNat 64 8))

theorem row112120 : ScalarRow table 0x112120 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x110)) (0x112120 + BitVec.ofNat 64 8)) 8) .none .zero (orR64M64Effect 0x112120 0 (.sib 4 none 0 (.d32 0x110))) := by
  safe_orR64M64_read8_none_zero (orR64M64Effect 0x112120 0 (.sib 4 none 0 (.d32 0x110))) (.operand (.sib 4 none 0 (.d32 0x110)) (0x112120 + BitVec.ofNat 64 8))

theorem row112128 : ScalarRow table 0x112128 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 5) (setccR8Effect 0x112128 3 3)) := by
  safe_setccR8_plain0_zero_none (atFlags (condHolds 5) (setccR8Effect 0x112128 3 3))

theorem row11212b : ScalarRow table 0x11212b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x78)) (0x11212b + BitVec.ofNat 64 4)) 4) .none .none (movR32M32LowEffect 0x11212b 2 (.sib 4 none 0 (.d8 0x78))) := by
  safe_movR32M32Low_read4_none_none (movR32M32LowEffect 0x11212b 2 (.sib 4 none 0 (.d8 0x78))) (.operand (.sib 4 none 0 (.d8 0x78)) (0x11212b + BitVec.ofNat 64 4))

theorem row11212f : ScalarRow table 0x11212f (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x11212f 6 (.sib 4 none 0 (.d32 0xb0))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x11212f 6 (.sib 4 none 0 (.d32 0xb0)))

theorem row112137 : ScalarRow table 0x112137 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x120)) (0x112137 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x112137 14 (.sib 4 none 0 (.d32 0x120))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112137 14 (.sib 4 none 0 (.d32 0x120))) (.operand (.sib 4 none 0 (.d32 0x120)) (0x112137 + BitVec.ofNat 64 8))

theorem row11213f : ScalarRow table 0x11213f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11213f 7 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11213f 7 14)

theorem row112142 : ScalarRow table 0x112142 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x80)) (0x112142 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x112142 1 (.sib 4 none 0 (.d32 0x80))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112142 1 (.sib 4 none 0 (.d32 0x80))) (.operand (.sib 4 none 0 (.d32 0x80)) (0x112142 + BitVec.ofNat 64 8))

theorem row11214a : ScalarRow table 0x11214a (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x1126c0) 0x11214f) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x1126c0) 0x11214f)

theorem row11214f : ScalarRow table 0x11214f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x58)) (0x11214f + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x11214f 0 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11214f 0 (.sib 4 none 0 (.d8 0x58))) (.operand (.sib 4 none 0 (.d8 0x58)) (0x11214f + BitVec.ofNat 64 5))

theorem row112154 : ScalarRow table 0x112154 (Window.mk .plain .stack 0) .none .none (xorR64Imm8Effect 0x112154 0 0x1) := by
  safe_xorR64Imm8_plain0_none_none (xorR64Imm8Effect 0x112154 0 0x1)

theorem row112158 : ScalarRow table 0x112158 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x60)) (0x112158 + BitVec.ofNat 64 5)) 8) .none .none (orR64M64Effect 0x112158 0 (.sib 4 none 0 (.d8 0x60))) := by
  safe_orR64M64_read8_none_none (orR64M64Effect 0x112158 0 (.sib 4 none 0 (.d8 0x60))) (.operand (.sib 4 none 0 (.d8 0x60)) (0x112158 + BitVec.ofNat 64 5))

theorem row11215d : ScalarRow table 0x11215d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x68)) (0x11215d + BitVec.ofNat 64 5)) 8) .none .none (orR64M64Effect 0x11215d 0 (.sib 4 none 0 (.d8 0x68))) := by
  safe_orR64M64_read8_none_none (orR64M64Effect 0x11215d 0 (.sib 4 none 0 (.d8 0x68))) (.operand (.sib 4 none 0 (.d8 0x68)) (0x11215d + BitVec.ofNat 64 5))

theorem row112162 : ScalarRow table 0x112162 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x70)) (0x112162 + BitVec.ofNat 64 5)) 8) .none .zero (orR64M64Effect 0x112162 0 (.sib 4 none 0 (.d8 0x70))) := by
  safe_orR64M64_read8_none_zero (orR64M64Effect 0x112162 0 (.sib 4 none 0 (.d8 0x70))) (.operand (.sib 4 none 0 (.d8 0x70)) (0x112162 + BitVec.ofNat 64 5))

theorem row112167 : ScalarRow table 0x112167 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 4) (setccR8Effect 0x112167 3 0)) := by
  safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x112167 3 0))

theorem row11216a : ScalarRow table 0x11216a (Window.mk .plain .stack 0) .none .none (andR8R8Effect 0x11216a 2 0 3) := by
  safe_andR8R8_plain0_none_none (andR8R8Effect 0x11216a 2 0 3)

theorem row11216c : ScalarRow table 0x11216c (Window.mk .write (.operand (.base 14 (.d8 0x20)) (0x11216c + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x11216c 4 0 (.base 14 (.d8 0x20))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x11216c 4 0 (.base 14 (.d8 0x20)))

theorem row112170 : ScalarRow table 0x112170 (Window.mk .plain .stack 0) .none .none (addR64Imm32Effect 0x112170 4 0x158) := by
  safe_addR64Imm32_plain0_none_none (addR64Imm32Effect 0x112170 4 0x158)

theorem row112177 : ScalarRow table 0x112177 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112177 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x112177 1 3) .stack

theorem row112178 : ScalarRow table 0x112178 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112178 2 12) := by
  safe_popR64_read8_none_none (popR64Effect 0x112178 2 12) .stack

theorem row11217a : ScalarRow table 0x11217a (Window.mk .read .stack 8) .none .none (popR64Effect 0x11217a 2 13) := by
  safe_popR64_read8_none_none (popR64Effect 0x11217a 2 13) .stack

theorem row11217c : ScalarRow table 0x11217c (Window.mk .read .stack 8) .none .none (popR64Effect 0x11217c 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x11217c 2 14) .stack


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
