-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111c31 : ScalarRow table 0x111c31 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xd0)) (0x111c31 + BitVec.ofNat 64 12)) 8) .none .none (movM64Imm32Effect 0x111c31 (.sib 4 none 0 (.d32 0xd0)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x111c31 (.sib 4 none 0 (.d32 0xd0)) 0x0)

theorem row111c3d : ScalarRow table 0x111c3d (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xc8)) (0x111c3d + BitVec.ofNat 64 12)) 8) .none .none (movM64Imm32Effect 0x111c3d (.sib 4 none 0 (.d32 0xc8)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x111c3d (.sib 4 none 0 (.d32 0xc8)) 0x0)

theorem row111c49 : ScalarRow table 0x111c49 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xc0)) (0x111c49 + BitVec.ofNat 64 12)) 8) .none .none (movM64Imm32Effect 0x111c49 (.sib 4 none 0 (.d32 0xc0)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x111c49 (.sib 4 none 0 (.d32 0xc0)) 0x0)

theorem row111c55 : ScalarRow table 0x111c55 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xb8)) (0x111c55 + BitVec.ofNat 64 12)) 8) .none .none (movM64Imm32Effect 0x111c55 (.sib 4 none 0 (.d32 0xb8)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x111c55 (.sib 4 none 0 (.d32 0xb8)) 0x0)

theorem row111c61 : ScalarRow table 0x111c61 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xb0)) (0x111c61 + BitVec.ofNat 64 12)) 8) .none .none (movM64Imm32Effect 0x111c61 (.sib 4 none 0 (.d32 0xb0)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x111c61 (.sib 4 none 0 (.d32 0xb0)) 0x0)

theorem row111c6d : ScalarRow table 0x111c6d (Window.mk .read (.operand (.base 8 (.d8 0x18)) (0x111c6d + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111c6d 0 (.base 8 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111c6d 0 (.base 8 (.d8 0x18))) (.operand (.base 8 (.d8 0x18)) (0x111c6d + BitVec.ofNat 64 4))

theorem row111c71 : ScalarRow table 0x111c71 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xf0)) (0x111c71 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111c71 0 (.sib 4 none 0 (.d32 0xf0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111c71 0 (.sib 4 none 0 (.d32 0xf0)))

theorem row111c79 : ScalarRow table 0x111c79 (Window.mk .read (.operand (.base 8 (.d8 0x10)) (0x111c79 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111c79 0 (.base 8 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111c79 0 (.base 8 (.d8 0x10))) (.operand (.base 8 (.d8 0x10)) (0x111c79 + BitVec.ofNat 64 4))

theorem row111c7d : ScalarRow table 0x111c7d (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xe8)) (0x111c7d + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111c7d 0 (.sib 4 none 0 (.d32 0xe8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111c7d 0 (.sib 4 none 0 (.d32 0xe8)))

theorem row111c85 : ScalarRow table 0x111c85 (Window.mk .read (.operand (.base 8 .none) (0x111c85 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x111c85 0 (.base 8 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111c85 0 (.base 8 .none)) (.operand (.base 8 .none) (0x111c85 + BitVec.ofNat 64 3))

theorem row111c88 : ScalarRow table 0x111c88 (Window.mk .read (.operand (.base 8 (.d8 0x8)) (0x111c88 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111c88 1 (.base 8 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111c88 1 (.base 8 (.d8 0x8))) (.operand (.base 8 (.d8 0x8)) (0x111c88 + BitVec.ofNat 64 4))

theorem row111c8c : ScalarRow table 0x111c8c (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xe0)) (0x111c8c + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111c8c 1 (.sib 4 none 0 (.d32 0xe0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111c8c 1 (.sib 4 none 0 (.d32 0xe0)))

theorem row111c94 : ScalarRow table 0x111c94 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xd8)) (0x111c94 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111c94 0 (.sib 4 none 0 (.d32 0xd8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111c94 0 (.sib 4 none 0 (.d32 0xd8)))

theorem row111c9c : ScalarRow table 0x111c9c (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xf8)) (0x111c9c + BitVec.ofNat 64 8)) 1) .none .none (movM8Imm8Effect 0x111c9c (.sib 4 none 0 (.d32 0xf8)) 0x0) := by
  safe_movM8Imm8_write1_none_none (movM8Imm8Effect 0x111c9c (.sib 4 none 0 (.d32 0xf8)) 0x0)

theorem row111ca4 : ScalarRow table 0x111ca4 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111ca4 5 5 0x1) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111ca4 5 5 0x1)

theorem row111ca9 : ScalarRow table 0x111ca9 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111ca9 5 2 0x24f) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111ca9 5 2 0x24f)

theorem row111cae : ScalarRow table 0x111cae (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111cae 13 (.sib 4 none 0 (.d8 0x8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111cae 13 (.sib 4 none 0 (.d8 0x8)))

theorem row111cb3 : ScalarRow table 0x111cb3 (Window.mk .plain .stack 0) .none .none (fun _ => jmpEffect 0x111cb3 5 ((0x262 : BitVec 32).signExtend 64)) := by
  safe_jmp_plain0_none_none (fun _ => jmpEffect 0x111cb3 5 ((0x262 : BitVec 32).signExtend 64))

theorem row111cc0 : ScalarRow table 0x111cc0 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111cc0 6 12 0x1) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111cc0 6 12 0x1)

theorem row111cc6 : ScalarRow table 0x111cc6 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x111cc6 3 14 14) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x111cc6 3 14 14)

theorem row111cc9 : ScalarRow table 0x111cc9 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x111cc9 2 3 3) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x111cc9 2 3 3)

theorem row111ccb : ScalarRow table 0x111ccb (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111ccb 6 15 0x1) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111ccb 6 15 0x1)

theorem row111cd1 : ScalarRow table 0x111cd1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111cd1 0 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111cd1 0 15)

theorem row111cd4 : ScalarRow table 0x111cd4 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111cd4 4 0 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111cd4 4 0 63)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
