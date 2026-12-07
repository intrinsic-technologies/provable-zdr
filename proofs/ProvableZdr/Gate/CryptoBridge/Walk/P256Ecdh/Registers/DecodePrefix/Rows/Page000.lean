-- Generated from the linked ECDH DecodePrefix instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodePrefix.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row112ed0 : ScalarRow table 0x112ed0 (Window.mk .write .push 8) .none .none (pushR64Effect 0x112ed0 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x112ed0 2 15)

theorem row112ed2 : ScalarRow table 0x112ed2 (Window.mk .write .push 8) .none .none (pushR64Effect 0x112ed2 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x112ed2 2 14)

theorem row112ed4 : ScalarRow table 0x112ed4 (Window.mk .write .push 8) .none .none (pushR64Effect 0x112ed4 2 13) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x112ed4 2 13)

theorem row112ed6 : ScalarRow table 0x112ed6 (Window.mk .write .push 8) .none .none (pushR64Effect 0x112ed6 2 12) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x112ed6 2 12)

theorem row112ed8 : ScalarRow table 0x112ed8 (Window.mk .write .push 8) .none .none (pushR64Effect 0x112ed8 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x112ed8 1 3)

theorem row112ed9 : ScalarRow table 0x112ed9 (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x112ed9 4 0x10) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x112ed9 4 0x10)

theorem row112edd : ScalarRow table 0x112edd (Window.mk .read (.operand (.base 6 .none) (0x112edd + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x112edd 14 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112edd 14 (.base 6 .none)) (.operand (.base 6 .none) (0x112edd + BitVec.ofNat 64 3))

theorem row112ee0 : ScalarRow table 0x112ee0 (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x112ee0 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112ee0 15 (.base 6 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112ee0 15 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x112ee0 + BitVec.ofNat 64 4))

theorem row112ee4 : ScalarRow table 0x112ee4 (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112ee4 3 14) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112ee4 3 14)

theorem row112ee7 : ScalarRow table 0x112ee7 (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112ee7 3 15) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112ee7 3 15)

theorem row112eea : ScalarRow table 0x112eea (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x112eea + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112eea 12 (.base 6 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112eea 12 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x112eea + BitVec.ofNat 64 4))

theorem row112eee : ScalarRow table 0x112eee (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112eee 3 12) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112eee 3 12)

theorem row112ef1 : ScalarRow table 0x112ef1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112ef1 3 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112ef1 3 7)

theorem row112ef4 : ScalarRow table 0x112ef4 (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x112ef4 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x112ef4 13 (.base 6 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x112ef4 13 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x112ef4 + BitVec.ofNat 64 4))

theorem row112ef8 : ScalarRow table 0x112ef8 (Window.mk .plain .stack 0) .none .none (bswapR64Effect 0x112ef8 3 13) := by
  safe_bswapR64_plain0_none_none (bswapR64Effect 0x112ef8 3 13)

theorem row112efb : ScalarRow table 0x112efb (Window.mk .plain .stack 0) .none .none (movR64Imm64Effect 0x112efb 0 0xc46353d039cdaaf) := by
  safe_movR64Imm64_plain0_none_none (movR64Imm64Effect 0x112efb 0 0xc46353d039cdaaf)

theorem row112f05 : ScalarRow table 0x112f05 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112f05 0 13) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112f05 0 13)

theorem row112f08 : ScalarRow table 0x112f08 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112f08 1 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112f08 1 13)

theorem row112f0b : ScalarRow table 0x112f0b (Window.mk .plain .stack 0) .none .none (notR64Effect 0x112f0b 1) := by
  safe_notR64_plain0_none_none (notR64Effect 0x112f0b 1)

theorem row112f0e : ScalarRow table 0x112f0e (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x112f0e 1 0) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x112f0e 1 0)

theorem row112f11 : ScalarRow table 0x112f11 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x112f11 4 1 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x112f11 4 1 63)

theorem row112f15 : ScalarRow table 0x112f15 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f15 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x112f15 1 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112f15 1 (.sib 4 none 0 (.d8 0x8)))

theorem row112f1a : ScalarRow table 0x112f1a (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x112f1a 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x112f1a 0 (.sib 4 none 0 (.d8 0x8)))

theorem row112f1f : ScalarRow table 0x112f1f (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x112f1f 2 2 2) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x112f1f 2 2 2)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
