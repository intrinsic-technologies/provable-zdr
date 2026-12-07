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
theorem row10b81a : ScalarRow table 0x10b81a (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b81a 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b81a 3 2 0xf)

theorem row10b81d : ScalarRow table 0x10b81d (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x16)) (0x10b81d + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b81d 4 2 (.sib 4 none 0 (.d8 0x16))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b81d 4 2 (.sib 4 none 0 (.d8 0x16)))

theorem row10b821 : ScalarRow table 0x10b821 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b821 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b821 3 1 4)

theorem row10b824 : ScalarRow table 0x10b824 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x17)) (0x10b824 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b824 4 1 (.sib 4 none 0 (.d8 0x17))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b824 4 1 (.sib 4 none 0 (.d8 0x17)))

theorem row10b828 : ScalarRow table 0x10b828 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x67)) (0x10b828 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b828 5 1 (.sib 4 none 0 (.d8 0x67))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b828 5 1 (.sib 4 none 0 (.d8 0x67))) (.operand (.sib 4 none 0 (.d8 0x67)) (0x10b828 + BitVec.ofNat 64 5))

theorem row10b82d : ScalarRow table 0x10b82d (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b82d 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b82d 2 2 1)

theorem row10b82f : ScalarRow table 0x10b82f (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b82f 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b82f 3 2 0xf)

theorem row10b832 : ScalarRow table 0x10b832 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x18)) (0x10b832 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b832 4 2 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b832 4 2 (.sib 4 none 0 (.d8 0x18)))

theorem row10b836 : ScalarRow table 0x10b836 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b836 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b836 3 1 4)

theorem row10b839 : ScalarRow table 0x10b839 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x19)) (0x10b839 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b839 4 1 (.sib 4 none 0 (.d8 0x19))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b839 4 1 (.sib 4 none 0 (.d8 0x19)))

theorem row10b83d : ScalarRow table 0x10b83d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x66)) (0x10b83d + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b83d 5 1 (.sib 4 none 0 (.d8 0x66))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b83d 5 1 (.sib 4 none 0 (.d8 0x66))) (.operand (.sib 4 none 0 (.d8 0x66)) (0x10b83d + BitVec.ofNat 64 5))

theorem row10b842 : ScalarRow table 0x10b842 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b842 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b842 2 2 1)

theorem row10b844 : ScalarRow table 0x10b844 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b844 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b844 3 2 0xf)

theorem row10b847 : ScalarRow table 0x10b847 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x1a)) (0x10b847 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b847 4 2 (.sib 4 none 0 (.d8 0x1a))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b847 4 2 (.sib 4 none 0 (.d8 0x1a)))

theorem row10b84b : ScalarRow table 0x10b84b (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b84b 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b84b 3 1 4)

theorem row10b84e : ScalarRow table 0x10b84e (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x1b)) (0x10b84e + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b84e 4 1 (.sib 4 none 0 (.d8 0x1b))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b84e 4 1 (.sib 4 none 0 (.d8 0x1b)))

theorem row10b852 : ScalarRow table 0x10b852 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x65)) (0x10b852 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b852 5 1 (.sib 4 none 0 (.d8 0x65))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b852 5 1 (.sib 4 none 0 (.d8 0x65))) (.operand (.sib 4 none 0 (.d8 0x65)) (0x10b852 + BitVec.ofNat 64 5))

theorem row10b857 : ScalarRow table 0x10b857 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b857 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b857 2 2 1)

theorem row10b859 : ScalarRow table 0x10b859 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b859 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b859 3 2 0xf)

theorem row10b85c : ScalarRow table 0x10b85c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x1c)) (0x10b85c + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b85c 4 2 (.sib 4 none 0 (.d8 0x1c))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b85c 4 2 (.sib 4 none 0 (.d8 0x1c)))

theorem row10b860 : ScalarRow table 0x10b860 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b860 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b860 3 1 4)

theorem row10b863 : ScalarRow table 0x10b863 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x1d)) (0x10b863 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b863 4 1 (.sib 4 none 0 (.d8 0x1d))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b863 4 1 (.sib 4 none 0 (.d8 0x1d)))

theorem row10b867 : ScalarRow table 0x10b867 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x63)) (0x10b867 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b867 5 1 (.sib 4 none 0 (.d8 0x63))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b867 5 1 (.sib 4 none 0 (.d8 0x63))) (.operand (.sib 4 none 0 (.d8 0x63)) (0x10b867 + BitVec.ofNat 64 5))

theorem row10b86c : ScalarRow table 0x10b86c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x64)) (0x10b86c + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b86c 5 2 (.sib 4 none 0 (.d8 0x64))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b86c 5 2 (.sib 4 none 0 (.d8 0x64))) (.operand (.sib 4 none 0 (.d8 0x64)) (0x10b86c + BitVec.ofNat 64 5))


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
