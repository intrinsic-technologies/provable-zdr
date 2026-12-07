-- Generated from the linked ECDH Select instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1132b2 : ScalarRow table 0x1132b2 (Window.mk .write (.operand (.base 0 (.d8 0x18)) (0x1132b2 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1132b2 6 (.base 0 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1132b2 6 (.base 0 (.d8 0x18)))

theorem row1132b6 : ScalarRow table 0x1132b6 (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x1132b6 4 0x1) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x1132b6 4 0x1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
