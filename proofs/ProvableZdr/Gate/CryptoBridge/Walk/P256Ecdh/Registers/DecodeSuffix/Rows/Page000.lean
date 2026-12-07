-- Generated from the linked ECDH DecodeSuffix instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodeSuffix.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row112fab : ScalarRow table 0x112fab (Window.mk .write (.operand (.base 3 .none) (0x112fab + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x112fab 13 (.base 3 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112fab 13 (.base 3 .none))

theorem row112fae : ScalarRow table 0x112fae (Window.mk .write (.operand (.base 3 (.d8 0x8)) (0x112fae + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x112fae 12 (.base 3 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112fae 12 (.base 3 (.d8 0x8)))

theorem row112fb2 : ScalarRow table 0x112fb2 (Window.mk .write (.operand (.base 3 (.d8 0x10)) (0x112fb2 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x112fb2 15 (.base 3 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112fb2 15 (.base 3 (.d8 0x10)))

theorem row112fb6 : ScalarRow table 0x112fb6 (Window.mk .write (.operand (.base 3 (.d8 0x18)) (0x112fb6 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x112fb6 14 (.base 3 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112fb6 14 (.base 3 (.d8 0x18)))

theorem row112fba : ScalarRow table 0x112fba (Window.mk .write (.operand (.base 3 (.d8 0x20)) (0x112fba + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x112fba 3 0 (.base 3 (.d8 0x20))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x112fba 3 0 (.base 3 (.d8 0x20)))

theorem row112fbd : ScalarRow table 0x112fbd (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112fbd 0 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112fbd 0 3)

theorem row112fc0 : ScalarRow table 0x112fc0 (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x112fc0 4 0x10) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x112fc0 4 0x10)

theorem row112fc4 : ScalarRow table 0x112fc4 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112fc4 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x112fc4 1 3) .stack

theorem row112fc5 : ScalarRow table 0x112fc5 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112fc5 2 12) := by
  safe_popR64_read8_none_none (popR64Effect 0x112fc5 2 12) .stack

theorem row112fc7 : ScalarRow table 0x112fc7 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112fc7 2 13) := by
  safe_popR64_read8_none_none (popR64Effect 0x112fc7 2 13) .stack

theorem row112fc9 : ScalarRow table 0x112fc9 (Window.mk .read .stack 8) .none .none (popR64Effect 0x112fc9 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x112fc9 2 14) .stack

theorem row112fcb : ScalarRow table 0x112fcb (Window.mk .read .stack 8) .none .none (popR64Effect 0x112fcb 2 15) := by
  safe_popR64_read8_none_none (popR64Effect 0x112fcb 2 15) .stack


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
