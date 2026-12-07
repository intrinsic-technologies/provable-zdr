-- Generated from the linked ECDH RadixReturn instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixReturn.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row10ba7f : ScalarRow table 0x10ba7f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10ba7f 0 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10ba7f 0 3)

theorem row10ba82 : ScalarRow table 0x10ba82 (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x10ba82 4 0x70) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x10ba82 4 0x70)

theorem row10ba86 : ScalarRow table 0x10ba86 (Window.mk .read .stack 8) .none .none (popR64Effect 0x10ba86 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x10ba86 1 3) .stack


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
