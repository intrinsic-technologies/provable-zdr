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
theorem row112f21 : ScalarRow table 0x112f21 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f21 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x112f21 2 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x112f21 2 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f21 + BitVec.ofNat 64 5))

theorem row112f26 : ScalarRow table 0x112f26 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x112f26 2 1 1) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x112f26 2 1 1)

theorem row112f28 : ScalarRow table 0x112f28 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x112f28 4 2 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x112f28 4 2 63)

theorem row112f2c : ScalarRow table 0x112f2c (Window.mk .plain .stack 0) .none .none (movR64Imm64Effect 0x112f2c 6 0x4319055258e8617c) := by
  safe_movR64Imm64_plain0_none_none (movR64Imm64Effect 0x112f2c 6 0x4319055258e8617c)

theorem row112f36 : ScalarRow table 0x112f36 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112f36 6 12) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112f36 6 12)

theorem row112f39 : ScalarRow table 0x112f39 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112f39 6 2) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112f39 6 2)

theorem row112f3c : ScalarRow table 0x112f3c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112f3c 2 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112f3c 2 12)

theorem row112f3f : ScalarRow table 0x112f3f (Window.mk .plain .stack 0) .none .none (notR64Effect 0x112f3f 2) := by
  safe_notR64_plain0_none_none (notR64Effect 0x112f3f 2)

theorem row112f42 : ScalarRow table 0x112f42 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x112f42 2 6) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x112f42 2 6)

theorem row112f45 : ScalarRow table 0x112f45 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x112f45 4 2 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x112f45 4 2 63)

theorem row112f49 : ScalarRow table 0x112f49 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f49 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x112f49 2 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112f49 2 (.sib 4 none 0 (.d8 0x8)))

theorem row112f4e : ScalarRow table 0x112f4e (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x112f4e 2 2 2) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x112f4e 2 2 2)

theorem row112f50 : ScalarRow table 0x112f50 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f50 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x112f50 2 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x112f50 2 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f50 + BitVec.ofNat 64 5))

theorem row112f55 : ScalarRow table 0x112f55 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x112f55 4 2 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x112f55 4 2 63)

theorem row112f59 : ScalarRow table 0x112f59 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112f59 2 15) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112f59 2 15)

theorem row112f5c : ScalarRow table 0x112f5c (Window.mk .plain .stack 0) .none .none (incR64Effect 0x112f5c 2) := by
  safe_incR64_plain0_none_none (incR64Effect 0x112f5c 2)

theorem row112f5f : ScalarRow table 0x112f5f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112f5f 6 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112f5f 6 15)

theorem row112f62 : ScalarRow table 0x112f62 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x112f62 6) := by
  safe_notR64_plain0_none_none (notR64Effect 0x112f62 6)

theorem row112f65 : ScalarRow table 0x112f65 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x112f65 6 2) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x112f65 6 2)

theorem row112f68 : ScalarRow table 0x112f68 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x112f68 4 6 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x112f68 4 6 63)

theorem row112f6c : ScalarRow table 0x112f6c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f6c + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x112f6c 6 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112f6c 6 (.sib 4 none 0 (.d8 0x8)))

theorem row112f71 : ScalarRow table 0x112f71 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f71 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x112f71 1 (.sib 4 none 0 (.d8 0x8))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x112f71 1 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f71 + BitVec.ofNat 64 5))

theorem row112f76 : ScalarRow table 0x112f76 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x112f76 4 1 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x112f76 4 1 63)

theorem row112f7a : ScalarRow table 0x112f7a (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112f7a 2 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112f7a 2 14)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
