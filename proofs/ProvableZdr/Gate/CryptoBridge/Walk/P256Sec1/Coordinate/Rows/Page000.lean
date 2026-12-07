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
theorem row108f70 : ScalarRow table 0x108f70 (Window.mk .write .push 8) .none .none (pushR64Effect 0x108f70 1 5) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x108f70 1 5)

theorem row108f71 : ScalarRow table 0x108f71 (Window.mk .write .push 8) .none .none (pushR64Effect 0x108f71 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x108f71 2 15)

theorem row108f73 : ScalarRow table 0x108f73 (Window.mk .write .push 8) .none .none (pushR64Effect 0x108f73 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x108f73 2 14)

theorem row108f75 : ScalarRow table 0x108f75 (Window.mk .write .push 8) .none .none (pushR64Effect 0x108f75 2 13) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x108f75 2 13)

theorem row108f77 : ScalarRow table 0x108f77 (Window.mk .write .push 8) .none .none (pushR64Effect 0x108f77 2 12) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x108f77 2 12)

theorem row108f79 : ScalarRow table 0x108f79 (Window.mk .write .push 8) .none .none (pushR64Effect 0x108f79 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x108f79 1 3)

theorem row108f7a : ScalarRow table 0x108f7a (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x108f7a 4 0x70) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x108f7a 4 0x70)

theorem row108f7e : ScalarRow table 0x108f7e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108f7e 14 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108f7e 14 8)

theorem row108f81 : ScalarRow table 0x108f81 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x50)) (0x108f81 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x108f81 8 (.sib 4 none 0 (.d8 0x50))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x108f81 8 (.sib 4 none 0 (.d8 0x50)))

theorem row108f86 : ScalarRow table 0x108f86 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108f86 9 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108f86 9 2)

theorem row108f89 : ScalarRow table 0x108f89 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x18)) (0x108f89 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x108f89 6 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x108f89 6 (.sib 4 none 0 (.d8 0x18)))

theorem row108f8e : ScalarRow table 0x108f8e (Window.mk .read (.operand (.base 2 .none) (0x108f8e + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x108f8e 2 (.base 2 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x108f8e 2 (.base 2 .none)) (.operand (.base 2 .none) (0x108f8e + BitVec.ofNat 64 3))

theorem row108f91 : ScalarRow table 0x108f91 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x48)) (0x108f91 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x108f91 2 (.sib 4 none 0 (.d8 0x48))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x108f91 2 (.sib 4 none 0 (.d8 0x48)))

theorem row108f96 : ScalarRow table 0x108f96 (Window.mk .read (.operand (.base 9 (.d8 0x8)) (0x108f96 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x108f96 10 (.base 9 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x108f96 10 (.base 9 (.d8 0x8))) (.operand (.base 9 (.d8 0x8)) (0x108f96 + BitVec.ofNat 64 4))

theorem row108f9a : ScalarRow table 0x108f9a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x108f9a + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x108f9a 10 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x108f9a 10 (.sib 4 none 0 (.d8 0x10)))

theorem row108f9f : ScalarRow table 0x108f9f (Window.mk .read (.operand (.base 1 .none) (0x108f9f + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x108f9f 15 (.base 1 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x108f9f 15 (.base 1 .none)) (.operand (.base 1 .none) (0x108f9f + BitVec.ofNat 64 3))

theorem row108fa2 : ScalarRow table 0x108fa2 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x20)) (0x108fa2 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x108fa2 15 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x108fa2 15 (.sib 4 none 0 (.d8 0x20)))

theorem row108fa7 : ScalarRow table 0x108fa7 (Window.mk .read (.operand (.base 6 .none) (0x108fa7 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x108fa7 11 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x108fa7 11 (.base 6 .none)) (.operand (.base 6 .none) (0x108fa7 + BitVec.ofNat 64 3))

theorem row108faa : ScalarRow table 0x108faa (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108faa 0 11) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108faa 0 11)

theorem row108fad : ScalarRow table 0x108fad (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x108fad 2) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x108fad 2)

theorem row108fb0 : ScalarRow table 0x108fb0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fb0 6 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fb0 6 0)

theorem row108fb3 : ScalarRow table 0x108fb3 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fb3 3 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fb3 3 2)

theorem row108fb6 : ScalarRow table 0x108fb6 (Window.mk .plain .stack 0) .none .none (imulR64R64Effect 0x108fb6 4 14 0) := by
  safe_imulR64R64_plain0_none_none (imulR64R64Effect 0x108fb6 4 14 0)

theorem row108fba : ScalarRow table 0x108fba (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x108fba 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x108fba 0 14)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
