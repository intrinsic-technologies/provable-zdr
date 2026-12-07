-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111b26 : ScalarRow table 0x111b26 (Window.mk .write (.operand (.base 6 (.d8 0x20)) (0x111b26 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111b26 4 5 (.base 6 (.d8 0x20))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111b26 4 5 (.base 6 (.d8 0x20)))

theorem row111b2a : ScalarRow table 0x111b2a (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x111b2a 4 0x78) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x111b2a 4 0x78)

theorem row111b2e : ScalarRow table 0x111b2e (Window.mk .read .stack 8) .none .none (popR64Effect 0x111b2e 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x111b2e 1 3) .stack

theorem row111b2f : ScalarRow table 0x111b2f (Window.mk .read .stack 8) .none .none (popR64Effect 0x111b2f 2 12) := by
  safe_popR64_read8_none_none (popR64Effect 0x111b2f 2 12) .stack

theorem row111b31 : ScalarRow table 0x111b31 (Window.mk .read .stack 8) .none .none (popR64Effect 0x111b31 2 13) := by
  safe_popR64_read8_none_none (popR64Effect 0x111b31 2 13) .stack

theorem row111b33 : ScalarRow table 0x111b33 (Window.mk .read .stack 8) .none .none (popR64Effect 0x111b33 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x111b33 2 14) .stack

theorem row111b35 : ScalarRow table 0x111b35 (Window.mk .read .stack 8) .none .none (popR64Effect 0x111b35 2 15) := by
  safe_popR64_read8_none_none (popR64Effect 0x111b35 2 15) .stack

theorem row111b37 : ScalarRow table 0x111b37 (Window.mk .read .stack 8) .none .none (popR64Effect 0x111b37 1 5) := by
  safe_popR64_read8_none_none (popR64Effect 0x111b37 1 5) .stack

theorem row111b38 : ScalarRow table 0x111b38 (Window.mk .ret .stack 8) .none .none (retEffect) := by
  safe_ret_ret8_none_none (retEffect) .stack

theorem row111b39 : ScalarRow table 0x111b39 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111b39 5 6 0x1b) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111b39 5 6 0x1b)

theorem row111b51 : ScalarRow table 0x111b51 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111b51 5 7 0x4) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111b51 5 7 0x4)

theorem row111b70 : ScalarRow table 0x111b70 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111b70 1 5) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111b70 1 5)

theorem row111b71 : ScalarRow table 0x111b71 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111b71 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111b71 2 15)

theorem row111b73 : ScalarRow table 0x111b73 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111b73 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111b73 2 14)

theorem row111b75 : ScalarRow table 0x111b75 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111b75 2 13) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111b75 2 13)

theorem row111b77 : ScalarRow table 0x111b77 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111b77 2 12) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111b77 2 12)

theorem row111b79 : ScalarRow table 0x111b79 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111b79 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111b79 1 3)

theorem row111b7a : ScalarRow table 0x111b7a (Window.mk .plain .stack 0) .none .none (subR64Imm32Effect 0x111b7a 4 0x158) := by
  safe_subR64Imm32_plain0_none_none (subR64Imm32Effect 0x111b7a 4 0x158)

theorem row111b81 : ScalarRow table 0x111b81 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x128)) (0x111b81 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111b81 1 (.sib 4 none 0 (.d32 0x128))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111b81 1 (.sib 4 none 0 (.d32 0x128)))

theorem row111b89 : ScalarRow table 0x111b89 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x120)) (0x111b89 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111b89 7 (.sib 4 none 0 (.d32 0x120))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111b89 7 (.sib 4 none 0 (.d32 0x120)))

theorem row111b91 : ScalarRow table 0x111b91 (Window.mk .plain .stack 0) .none .none (movR64Imm64Effect 0x111b91 9 0x7fffffffffffffff) := by
  safe_movR64Imm64_plain0_none_none (movR64Imm64Effect 0x111b91 9 0x7fffffffffffffff)

theorem row111b9b : ScalarRow table 0x111b9b (Window.mk .read (.operand (.base 6 .none) (0x111b9b + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x111b9b 0 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111b9b 0 (.base 6 .none)) (.operand (.base 6 .none) (0x111b9b + BitVec.ofNat 64 3))

theorem row111b9e : ScalarRow table 0x111b9e (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x108)) (0x111b9e + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111b9e 0 (.sib 4 none 0 (.d32 0x108))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111b9e 0 (.sib 4 none 0 (.d32 0x108)))

theorem row111ba6 : ScalarRow table 0x111ba6 (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x111ba6 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111ba6 0 (.base 6 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111ba6 0 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x111ba6 + BitVec.ofNat 64 4))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
