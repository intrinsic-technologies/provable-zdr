-- Generated from the linked ECDH RadixStart instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row10b720 : ScalarRow table 0x10b720 (Window.mk .write .push 8) .none .none (pushR64Effect 0x10b720 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x10b720 1 3)

theorem row10b721 : ScalarRow table 0x10b721 (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x10b721 4 0x70) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x10b721 4 0x70)

theorem row10b725 : ScalarRow table 0x10b725 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10b725 3 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10b725 3 7)

theorem row10b728 : ScalarRow table 0x10b728 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x48)) (0x10b728 + BitVec.ofNat 64 5)) 1) .none .none (movM8Imm8Effect 0x10b728 (.sib 4 none 0 (.d8 0x48)) 0x0) := by
  safe_movM8Imm8_write1_none_none (movM8Imm8Effect 0x10b728 (.sib 4 none 0 (.d8 0x48)) 0x0)

theorem row10b72d : ScalarRow table 0x10b72d (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x40)) (0x10b72d + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b72d (.sib 4 none 0 (.d8 0x40)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b72d (.sib 4 none 0 (.d8 0x40)) 0x0)

theorem row10b736 : ScalarRow table 0x10b736 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x38)) (0x10b736 + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b736 (.sib 4 none 0 (.d8 0x38)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b736 (.sib 4 none 0 (.d8 0x38)) 0x0)

theorem row10b73f : ScalarRow table 0x10b73f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x30)) (0x10b73f + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b73f (.sib 4 none 0 (.d8 0x30)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b73f (.sib 4 none 0 (.d8 0x30)) 0x0)

theorem row10b748 : ScalarRow table 0x10b748 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x28)) (0x10b748 + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b748 (.sib 4 none 0 (.d8 0x28)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b748 (.sib 4 none 0 (.d8 0x28)) 0x0)

theorem row10b751 : ScalarRow table 0x10b751 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x20)) (0x10b751 + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b751 (.sib 4 none 0 (.d8 0x20)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b751 (.sib 4 none 0 (.d8 0x20)) 0x0)

theorem row10b75a : ScalarRow table 0x10b75a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x18)) (0x10b75a + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b75a (.sib 4 none 0 (.d8 0x18)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b75a (.sib 4 none 0 (.d8 0x18)) 0x0)

theorem row10b763 : ScalarRow table 0x10b763 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x10b763 + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b763 (.sib 4 none 0 (.d8 0x10)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b763 (.sib 4 none 0 (.d8 0x10)) 0x0)

theorem row10b76c : ScalarRow table 0x10b76c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x10b76c + BitVec.ofNat 64 9)) 8) .none .none (movM64Imm32Effect 0x10b76c (.sib 4 none 0 (.d8 0x8)) 0x0) := by
  safe_movM64Imm32_write8_none_none (movM64Imm32Effect 0x10b76c (.sib 4 none 0 (.d8 0x8)) 0x0)

theorem row10b775 : ScalarRow table 0x10b775 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x10b775 7 (.sib 4 none 0 (.d8 0x50))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x10b775 7 (.sib 4 none 0 (.d8 0x50)))

theorem row10b77a : ScalarRow table 0x10b77a (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x112ea0) 0x10b77f) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x112ea0) 0x10b77f)

theorem row112ea0 : ScalarRow table 0x112ea0 (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x112ea0 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112ea0 1 (.base 6 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112ea0 1 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x112ea0 + BitVec.ofNat 64 4))

theorem row112ea4 : ScalarRow table 0x112ea4 (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112ea4 3 1) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112ea4 3 1)

theorem row112ea7 : ScalarRow table 0x112ea7 (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x112ea7 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112ea7 2 (.base 6 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112ea7 2 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x112ea7 + BitVec.ofNat 64 4))

theorem row112eab : ScalarRow table 0x112eab (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112eab 3 2) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112eab 3 2)

theorem row112eae : ScalarRow table 0x112eae (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112eae 0 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112eae 0 7)

theorem row112eb1 : ScalarRow table 0x112eb1 (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x112eb1 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112eb1 7 (.base 6 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112eb1 7 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x112eb1 + BitVec.ofNat 64 4))

theorem row112eb5 : ScalarRow table 0x112eb5 (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112eb5 3 7) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112eb5 3 7)

theorem row112eb8 : ScalarRow table 0x112eb8 (Window.mk .read (.operand (.base 6 .none) (0x112eb8 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x112eb8 6 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112eb8 6 (.base 6 .none)) (.operand (.base 6 .none) (0x112eb8 + BitVec.ofNat 64 3))

theorem row112ebb : ScalarRow table 0x112ebb (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112ebb 3 6) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112ebb 3 6)

theorem row112ebe : ScalarRow table 0x112ebe (Window.mk .write (.operand (.base 0 .none) (0x112ebe + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x112ebe 1 (.base 0 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112ebe 1 (.base 0 .none))


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
