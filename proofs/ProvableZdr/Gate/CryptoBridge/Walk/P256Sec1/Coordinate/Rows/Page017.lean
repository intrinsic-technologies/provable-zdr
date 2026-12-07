-- Generated from the linked coordinate Montgomery multiplier.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row109529 : ScalarRow table 0x109529 (Window.mk .read .stack 8) .none .none (popR64Effect 0x109529 2 15) := by
  safe_popR64_read8_none_none (popR64Effect 0x109529 2 15) .stack

theorem row10952b : ScalarRow table 0x10952b (Window.mk .read .stack 8) .none .none (popR64Effect 0x10952b 1 5) := by
  safe_popR64_read8_none_none (popR64Effect 0x10952b 1 5) .stack


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
