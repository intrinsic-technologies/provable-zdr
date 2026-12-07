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
theorem row113260 : ScalarRow table 0x113260 (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x113260 4 0x1) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x113260 4 0x1)

theorem row113264 : ScalarRow table 0x113264 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x113264 0 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x113264 0 7)

theorem row113267 : ScalarRow table 0x113267 (Window.mk .read (.operand (.base 6 .none) (0x113267 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x113267 7 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x113267 7 (.base 6 .none)) (.operand (.base 6 .none) (0x113267 + BitVec.ofNat 64 3))

theorem row11326a : ScalarRow table 0x11326a (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x11326a + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x11326a 8 (.base 6 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11326a 8 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x11326a + BitVec.ofNat 64 4))

theorem row11326e : ScalarRow table 0x11326e (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x11326e + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x11326e 9 (.base 6 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11326e 9 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x11326e + BitVec.ofNat 64 4))

theorem row113272 : ScalarRow table 0x113272 (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x113272 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x113272 6 (.base 6 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x113272 6 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x113272 + BitVec.ofNat 64 4))

theorem row113276 : ScalarRow table 0x113276 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x113276 + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x113276 3 1 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x113276 3 1 (.sib 4 none 0 .none))

theorem row113279 : ScalarRow table 0x113279 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x113279 1 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x113279 1 4)

theorem row11327c : ScalarRow table 0x11327c (Window.mk .read (.operand (.sib 4 none 0 .none) (0x11327c + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x11327c 4 1 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x11327c 4 1 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x11327c + BitVec.ofNat 64 4))

theorem row113280 : ScalarRow table 0x113280 (Window.mk .read (.operand (.base 2 .none) (0x113280 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x113280 10 (.base 2 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x113280 10 (.base 2 .none)) (.operand (.base 2 .none) (0x113280 + BitVec.ofNat 64 3))

theorem row113283 : ScalarRow table 0x113283 (Window.mk .read (.operand (.base 2 (.d8 0x8)) (0x113283 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x113283 11 (.base 2 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x113283 11 (.base 2 (.d8 0x8))) (.operand (.base 2 (.d8 0x8)) (0x113283 + BitVec.ofNat 64 4))

theorem row113287 : ScalarRow table 0x113287 (Window.mk .plain .stack 0) .none .zero (testR8R8Effect 0x113287 2 1 1) := by
  safe_testR8R8_plain0_none_zero (testR8R8Effect 0x113287 2 1 1)

theorem row113289 : ScalarRow table 0x113289 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 5) (cmovR64R64Effect 0x113289 4 7 10)) := by
  safe_cmovR64R64_plain0_zero_none (atFlags (condHolds 5) (cmovR64R64Effect 0x113289 4 7 10))

theorem row11328d : ScalarRow table 0x11328d (Window.mk .plain .stack 0) .none .zero (testR8R8Effect 0x11328d 2 1 1) := by
  safe_testR8R8_plain0_none_zero (testR8R8Effect 0x11328d 2 1 1)

theorem row11328f : ScalarRow table 0x11328f (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 5) (cmovR64R64Effect 0x11328f 4 8 11)) := by
  safe_cmovR64R64_plain0_zero_none (atFlags (condHolds 5) (cmovR64R64Effect 0x11328f 4 8 11))

theorem row113293 : ScalarRow table 0x113293 (Window.mk .read (.operand (.base 2 (.d8 0x10)) (0x113293 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x113293 10 (.base 2 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x113293 10 (.base 2 (.d8 0x10))) (.operand (.base 2 (.d8 0x10)) (0x113293 + BitVec.ofNat 64 4))

theorem row113297 : ScalarRow table 0x113297 (Window.mk .plain .stack 0) .none .zero (testR8R8Effect 0x113297 2 1 1) := by
  safe_testR8R8_plain0_none_zero (testR8R8Effect 0x113297 2 1 1)

theorem row113299 : ScalarRow table 0x113299 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 5) (cmovR64R64Effect 0x113299 4 9 10)) := by
  safe_cmovR64R64_plain0_zero_none (atFlags (condHolds 5) (cmovR64R64Effect 0x113299 4 9 10))

theorem row11329d : ScalarRow table 0x11329d (Window.mk .read (.operand (.base 2 (.d8 0x18)) (0x11329d + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x11329d 2 (.base 2 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11329d 2 (.base 2 (.d8 0x18))) (.operand (.base 2 (.d8 0x18)) (0x11329d + BitVec.ofNat 64 4))

theorem row1132a1 : ScalarRow table 0x1132a1 (Window.mk .plain .stack 0) .none .zero (testR8R8Effect 0x1132a1 2 1 1) := by
  safe_testR8R8_plain0_none_zero (testR8R8Effect 0x1132a1 2 1 1)

theorem row1132a3 : ScalarRow table 0x1132a3 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 5) (cmovR64R64Effect 0x1132a3 4 6 2)) := by
  safe_cmovR64R64_plain0_zero_none (atFlags (condHolds 5) (cmovR64R64Effect 0x1132a3 4 6 2))

theorem row1132a7 : ScalarRow table 0x1132a7 (Window.mk .write (.operand (.base 0 .none) (0x1132a7 + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x1132a7 7 (.base 0 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1132a7 7 (.base 0 .none))

theorem row1132aa : ScalarRow table 0x1132aa (Window.mk .write (.operand (.base 0 (.d8 0x8)) (0x1132aa + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1132aa 8 (.base 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1132aa 8 (.base 0 (.d8 0x8)))

theorem row1132ae : ScalarRow table 0x1132ae (Window.mk .write (.operand (.base 0 (.d8 0x10)) (0x1132ae + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1132ae 9 (.base 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1132ae 9 (.base 0 (.d8 0x10)))


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
