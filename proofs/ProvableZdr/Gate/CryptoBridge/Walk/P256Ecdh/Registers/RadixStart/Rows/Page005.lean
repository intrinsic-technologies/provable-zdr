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
theorem row10b8c4 : ScalarRow table 0x10b8c4 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b8c4 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b8c4 3 2 0xf)

theorem row10b8c7 : ScalarRow table 0x10b8c7 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x26)) (0x10b8c7 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8c7 4 2 (.sib 4 none 0 (.d8 0x26))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8c7 4 2 (.sib 4 none 0 (.d8 0x26)))

theorem row10b8cb : ScalarRow table 0x10b8cb (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b8cb 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b8cb 3 1 4)

theorem row10b8ce : ScalarRow table 0x10b8ce (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x27)) (0x10b8ce + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8ce 4 1 (.sib 4 none 0 (.d8 0x27))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8ce 4 1 (.sib 4 none 0 (.d8 0x27)))

theorem row10b8d2 : ScalarRow table 0x10b8d2 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x5f)) (0x10b8d2 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b8d2 5 1 (.sib 4 none 0 (.d8 0x5f))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b8d2 5 1 (.sib 4 none 0 (.d8 0x5f))) (.operand (.sib 4 none 0 (.d8 0x5f)) (0x10b8d2 + BitVec.ofNat 64 5))

theorem row10b8d7 : ScalarRow table 0x10b8d7 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b8d7 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b8d7 2 2 1)

theorem row10b8d9 : ScalarRow table 0x10b8d9 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b8d9 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b8d9 3 2 0xf)

theorem row10b8dc : ScalarRow table 0x10b8dc (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x28)) (0x10b8dc + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8dc 4 2 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8dc 4 2 (.sib 4 none 0 (.d8 0x28)))

theorem row10b8e0 : ScalarRow table 0x10b8e0 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b8e0 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b8e0 3 1 4)

theorem row10b8e3 : ScalarRow table 0x10b8e3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x29)) (0x10b8e3 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8e3 4 1 (.sib 4 none 0 (.d8 0x29))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8e3 4 1 (.sib 4 none 0 (.d8 0x29)))

theorem row10b8e7 : ScalarRow table 0x10b8e7 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x5e)) (0x10b8e7 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b8e7 5 1 (.sib 4 none 0 (.d8 0x5e))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b8e7 5 1 (.sib 4 none 0 (.d8 0x5e))) (.operand (.sib 4 none 0 (.d8 0x5e)) (0x10b8e7 + BitVec.ofNat 64 5))

theorem row10b8ec : ScalarRow table 0x10b8ec (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b8ec 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b8ec 2 2 1)

theorem row10b8ee : ScalarRow table 0x10b8ee (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b8ee 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b8ee 3 2 0xf)

theorem row10b8f1 : ScalarRow table 0x10b8f1 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x2a)) (0x10b8f1 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8f1 4 2 (.sib 4 none 0 (.d8 0x2a))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8f1 4 2 (.sib 4 none 0 (.d8 0x2a)))

theorem row10b8f5 : ScalarRow table 0x10b8f5 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b8f5 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b8f5 3 1 4)

theorem row10b8f8 : ScalarRow table 0x10b8f8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x2b)) (0x10b8f8 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8f8 4 1 (.sib 4 none 0 (.d8 0x2b))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8f8 4 1 (.sib 4 none 0 (.d8 0x2b)))

theorem row10b8fc : ScalarRow table 0x10b8fc (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x5d)) (0x10b8fc + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b8fc 5 1 (.sib 4 none 0 (.d8 0x5d))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b8fc 5 1 (.sib 4 none 0 (.d8 0x5d))) (.operand (.sib 4 none 0 (.d8 0x5d)) (0x10b8fc + BitVec.ofNat 64 5))

theorem row10b901 : ScalarRow table 0x10b901 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b901 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b901 2 2 1)

theorem row10b903 : ScalarRow table 0x10b903 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b903 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b903 3 2 0xf)

theorem row10b906 : ScalarRow table 0x10b906 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x2c)) (0x10b906 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b906 4 2 (.sib 4 none 0 (.d8 0x2c))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b906 4 2 (.sib 4 none 0 (.d8 0x2c)))

theorem row10b90a : ScalarRow table 0x10b90a (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b90a 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b90a 3 1 4)

theorem row10b90d : ScalarRow table 0x10b90d (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x2d)) (0x10b90d + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b90d 4 1 (.sib 4 none 0 (.d8 0x2d))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b90d 4 1 (.sib 4 none 0 (.d8 0x2d)))

theorem row10b911 : ScalarRow table 0x10b911 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x5c)) (0x10b911 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b911 5 1 (.sib 4 none 0 (.d8 0x5c))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b911 5 1 (.sib 4 none 0 (.d8 0x5c))) (.operand (.sib 4 none 0 (.d8 0x5c)) (0x10b911 + BitVec.ofNat 64 5))

theorem row10b916 : ScalarRow table 0x10b916 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b916 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b916 2 2 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
