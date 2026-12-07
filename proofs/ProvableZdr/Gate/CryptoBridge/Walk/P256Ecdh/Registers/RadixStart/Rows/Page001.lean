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
theorem row112ec1 : ScalarRow table 0x112ec1 (Window.mk .write (.operand (.base 0 (.d8 0x8)) (0x112ec1 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x112ec1 2 (.base 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112ec1 2 (.base 0 (.d8 0x8)))

theorem row112ec5 : ScalarRow table 0x112ec5 (Window.mk .write (.operand (.base 0 (.d8 0x10)) (0x112ec5 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x112ec5 7 (.base 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112ec5 7 (.base 0 (.d8 0x10)))

theorem row112ec9 : ScalarRow table 0x112ec9 (Window.mk .write (.operand (.base 0 (.d8 0x18)) (0x112ec9 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x112ec9 6 (.base 0 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x112ec9 6 (.base 0 (.d8 0x18)))

theorem row112ecd : ScalarRow table 0x112ecd (Window.mk .ret .stack 8) .none .none (retEffect) := by
  safe_ret_ret8_none_none (retEffect) .stack

theorem row10b77f : ScalarRow table 0x10b77f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x6f)) (0x10b77f + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b77f 5 1 (.sib 4 none 0 (.d8 0x6f))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b77f 5 1 (.sib 4 none 0 (.d8 0x6f))) (.operand (.sib 4 none 0 (.d8 0x6f)) (0x10b77f + BitVec.ofNat 64 5))

theorem row10b784 : ScalarRow table 0x10b784 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b784 2 0 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b784 2 0 1)

theorem row10b786 : ScalarRow table 0x10b786 (Window.mk .plain .stack 0) .none .none (andAlImm8Effect 0x10b786 0xf) := by
  safe_andAlImm8_plain0_none_none (andAlImm8Effect 0x10b786 0xf)

theorem row10b788 : ScalarRow table 0x10b788 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x10b788 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b788 4 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b788 4 0 (.sib 4 none 0 (.d8 0x8)))

theorem row10b78c : ScalarRow table 0x10b78c (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b78c 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b78c 3 1 4)

theorem row10b78f : ScalarRow table 0x10b78f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x9)) (0x10b78f + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b78f 4 1 (.sib 4 none 0 (.d8 0x9))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b78f 4 1 (.sib 4 none 0 (.d8 0x9)))

theorem row10b793 : ScalarRow table 0x10b793 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x6e)) (0x10b793 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b793 5 1 (.sib 4 none 0 (.d8 0x6e))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b793 5 1 (.sib 4 none 0 (.d8 0x6e))) (.operand (.sib 4 none 0 (.d8 0x6e)) (0x10b793 + BitVec.ofNat 64 5))

theorem row10b798 : ScalarRow table 0x10b798 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b798 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b798 2 2 1)

theorem row10b79a : ScalarRow table 0x10b79a (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b79a 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b79a 3 2 0xf)

theorem row10b79d : ScalarRow table 0x10b79d (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xa)) (0x10b79d + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b79d 4 2 (.sib 4 none 0 (.d8 0xa))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b79d 4 2 (.sib 4 none 0 (.d8 0xa)))

theorem row10b7a1 : ScalarRow table 0x10b7a1 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b7a1 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b7a1 3 1 4)

theorem row10b7a4 : ScalarRow table 0x10b7a4 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xb)) (0x10b7a4 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7a4 4 1 (.sib 4 none 0 (.d8 0xb))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7a4 4 1 (.sib 4 none 0 (.d8 0xb)))

theorem row10b7a8 : ScalarRow table 0x10b7a8 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x6d)) (0x10b7a8 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b7a8 5 1 (.sib 4 none 0 (.d8 0x6d))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b7a8 5 1 (.sib 4 none 0 (.d8 0x6d))) (.operand (.sib 4 none 0 (.d8 0x6d)) (0x10b7a8 + BitVec.ofNat 64 5))

theorem row10b7ad : ScalarRow table 0x10b7ad (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b7ad 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b7ad 2 2 1)

theorem row10b7af : ScalarRow table 0x10b7af (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b7af 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b7af 3 2 0xf)

theorem row10b7b2 : ScalarRow table 0x10b7b2 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xc)) (0x10b7b2 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7b2 4 2 (.sib 4 none 0 (.d8 0xc))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7b2 4 2 (.sib 4 none 0 (.d8 0xc)))

theorem row10b7b6 : ScalarRow table 0x10b7b6 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b7b6 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b7b6 3 1 4)

theorem row10b7b9 : ScalarRow table 0x10b7b9 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xd)) (0x10b7b9 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7b9 4 1 (.sib 4 none 0 (.d8 0xd))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7b9 4 1 (.sib 4 none 0 (.d8 0xd)))

theorem row10b7bd : ScalarRow table 0x10b7bd (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x6c)) (0x10b7bd + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b7bd 5 1 (.sib 4 none 0 (.d8 0x6c))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b7bd 5 1 (.sib 4 none 0 (.d8 0x6c))) (.operand (.sib 4 none 0 (.d8 0x6c)) (0x10b7bd + BitVec.ofNat 64 5))

theorem row10b7c2 : ScalarRow table 0x10b7c2 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b7c2 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b7c2 2 2 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
