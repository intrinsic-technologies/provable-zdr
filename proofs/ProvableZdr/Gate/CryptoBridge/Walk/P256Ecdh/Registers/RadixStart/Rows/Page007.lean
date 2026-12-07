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
theorem row10b96c : ScalarRow table 0x10b96c (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b96c 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b96c 3 2 0xf)

theorem row10b96f : ScalarRow table 0x10b96f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x36)) (0x10b96f + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b96f 4 2 (.sib 4 none 0 (.d8 0x36))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b96f 4 2 (.sib 4 none 0 (.d8 0x36)))

theorem row10b973 : ScalarRow table 0x10b973 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b973 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b973 3 1 4)

theorem row10b976 : ScalarRow table 0x10b976 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x37)) (0x10b976 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b976 4 1 (.sib 4 none 0 (.d8 0x37))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b976 4 1 (.sib 4 none 0 (.d8 0x37)))

theorem row10b97a : ScalarRow table 0x10b97a (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x57)) (0x10b97a + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b97a 5 1 (.sib 4 none 0 (.d8 0x57))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b97a 5 1 (.sib 4 none 0 (.d8 0x57))) (.operand (.sib 4 none 0 (.d8 0x57)) (0x10b97a + BitVec.ofNat 64 5))

theorem row10b97f : ScalarRow table 0x10b97f (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b97f 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b97f 2 2 1)

theorem row10b981 : ScalarRow table 0x10b981 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b981 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b981 3 2 0xf)

theorem row10b984 : ScalarRow table 0x10b984 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x38)) (0x10b984 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b984 4 2 (.sib 4 none 0 (.d8 0x38))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b984 4 2 (.sib 4 none 0 (.d8 0x38)))

theorem row10b988 : ScalarRow table 0x10b988 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b988 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b988 3 1 4)

theorem row10b98b : ScalarRow table 0x10b98b (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x39)) (0x10b98b + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b98b 4 1 (.sib 4 none 0 (.d8 0x39))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b98b 4 1 (.sib 4 none 0 (.d8 0x39)))

theorem row10b98f : ScalarRow table 0x10b98f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x56)) (0x10b98f + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b98f 5 1 (.sib 4 none 0 (.d8 0x56))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b98f 5 1 (.sib 4 none 0 (.d8 0x56))) (.operand (.sib 4 none 0 (.d8 0x56)) (0x10b98f + BitVec.ofNat 64 5))

theorem row10b994 : ScalarRow table 0x10b994 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b994 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b994 2 2 1)

theorem row10b996 : ScalarRow table 0x10b996 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b996 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b996 3 2 0xf)

theorem row10b999 : ScalarRow table 0x10b999 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3a)) (0x10b999 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b999 4 2 (.sib 4 none 0 (.d8 0x3a))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b999 4 2 (.sib 4 none 0 (.d8 0x3a)))

theorem row10b99d : ScalarRow table 0x10b99d (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b99d 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b99d 3 1 4)

theorem row10b9a0 : ScalarRow table 0x10b9a0 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3b)) (0x10b9a0 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9a0 4 1 (.sib 4 none 0 (.d8 0x3b))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9a0 4 1 (.sib 4 none 0 (.d8 0x3b)))

theorem row10b9a4 : ScalarRow table 0x10b9a4 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x55)) (0x10b9a4 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b9a4 5 1 (.sib 4 none 0 (.d8 0x55))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b9a4 5 1 (.sib 4 none 0 (.d8 0x55))) (.operand (.sib 4 none 0 (.d8 0x55)) (0x10b9a4 + BitVec.ofNat 64 5))

theorem row10b9a9 : ScalarRow table 0x10b9a9 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b9a9 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b9a9 2 2 1)

theorem row10b9ab : ScalarRow table 0x10b9ab (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b9ab 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b9ab 3 2 0xf)

theorem row10b9ae : ScalarRow table 0x10b9ae (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3c)) (0x10b9ae + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9ae 4 2 (.sib 4 none 0 (.d8 0x3c))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9ae 4 2 (.sib 4 none 0 (.d8 0x3c)))

theorem row10b9b2 : ScalarRow table 0x10b9b2 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b9b2 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b9b2 3 1 4)

theorem row10b9b5 : ScalarRow table 0x10b9b5 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3d)) (0x10b9b5 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9b5 4 1 (.sib 4 none 0 (.d8 0x3d))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9b5 4 1 (.sib 4 none 0 (.d8 0x3d)))

theorem row10b9b9 : ScalarRow table 0x10b9b9 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x54)) (0x10b9b9 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b9b9 5 1 (.sib 4 none 0 (.d8 0x54))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b9b9 5 1 (.sib 4 none 0 (.d8 0x54))) (.operand (.sib 4 none 0 (.d8 0x54)) (0x10b9b9 + BitVec.ofNat 64 5))

theorem row10b9be : ScalarRow table 0x10b9be (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b9be 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b9be 2 2 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
