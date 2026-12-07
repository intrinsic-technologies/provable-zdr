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
theorem row112f7d : ScalarRow table 0x112f7d (Window.mk .plain .stack 0) .none .none (notR64Effect 0x112f7d 2) := by
  safe_notR64_plain0_none_none (notR64Effect 0x112f7d 2)

theorem row112f80 : ScalarRow table 0x112f80 (Window.mk .plain .stack 0) .none .none (movR64Imm64Effect 0x112f80 6 0x100000000) := by
  safe_movR64Imm64_plain0_none_none (movR64Imm64Effect 0x112f80 6 0x100000000)

theorem row112f8a : ScalarRow table 0x112f8a (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112f8a 6 14) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112f8a 6 14)

theorem row112f8d : ScalarRow table 0x112f8d (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x112f8d 6 1) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x112f8d 6 1)

theorem row112f90 : ScalarRow table 0x112f90 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x112f90 6 2) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x112f90 6 2)

theorem row112f93 : ScalarRow table 0x112f93 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x112f93 4 6 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x112f93 4 6 63)

theorem row112f97 : ScalarRow table 0x112f97 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f97 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x112f97 6 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112f97 6 (.sib 4 none 0 (.d8 0x8)))

theorem row112f9c : ScalarRow table 0x112f9c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f9c + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x112f9c 5 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x112f9c 5 0 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112f9c + BitVec.ofNat 64 5))

theorem row112fa1 : ScalarRow table 0x112fa1 (Window.mk .plain .stack 0) .none .none (andAlImm8Effect 0x112fa1 0x1) := by
  safe_andAlImm8_plain0_none_none (andAlImm8Effect 0x112fa1 0x1)

theorem row112fa3 : ScalarRow table 0x112fa3 (Window.mk .plain .stack 0) .none .none (movzxR32R8Effect 0x112fa3 3 7 0) := by
  safe_movzxR32R8_plain0_none_none (movzxR32R8Effect 0x112fa3 3 7 0)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodePrefix
