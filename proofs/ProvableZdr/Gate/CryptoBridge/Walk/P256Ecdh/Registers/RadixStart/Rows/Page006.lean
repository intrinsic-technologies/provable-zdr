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
theorem row10b918 : ScalarRow table 0x10b918 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b918 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b918 3 2 0xf)

theorem row10b91b : ScalarRow table 0x10b91b (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x2e)) (0x10b91b + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b91b 4 2 (.sib 4 none 0 (.d8 0x2e))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b91b 4 2 (.sib 4 none 0 (.d8 0x2e)))

theorem row10b91f : ScalarRow table 0x10b91f (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b91f 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b91f 3 1 4)

theorem row10b922 : ScalarRow table 0x10b922 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x2f)) (0x10b922 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b922 4 1 (.sib 4 none 0 (.d8 0x2f))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b922 4 1 (.sib 4 none 0 (.d8 0x2f)))

theorem row10b926 : ScalarRow table 0x10b926 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x5b)) (0x10b926 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b926 5 1 (.sib 4 none 0 (.d8 0x5b))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b926 5 1 (.sib 4 none 0 (.d8 0x5b))) (.operand (.sib 4 none 0 (.d8 0x5b)) (0x10b926 + BitVec.ofNat 64 5))

theorem row10b92b : ScalarRow table 0x10b92b (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b92b 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b92b 2 2 1)

theorem row10b92d : ScalarRow table 0x10b92d (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b92d 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b92d 3 2 0xf)

theorem row10b930 : ScalarRow table 0x10b930 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x30)) (0x10b930 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b930 4 2 (.sib 4 none 0 (.d8 0x30))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b930 4 2 (.sib 4 none 0 (.d8 0x30)))

theorem row10b934 : ScalarRow table 0x10b934 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b934 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b934 3 1 4)

theorem row10b937 : ScalarRow table 0x10b937 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x31)) (0x10b937 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b937 4 1 (.sib 4 none 0 (.d8 0x31))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b937 4 1 (.sib 4 none 0 (.d8 0x31)))

theorem row10b93b : ScalarRow table 0x10b93b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x5a)) (0x10b93b + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b93b 5 1 (.sib 4 none 0 (.d8 0x5a))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b93b 5 1 (.sib 4 none 0 (.d8 0x5a))) (.operand (.sib 4 none 0 (.d8 0x5a)) (0x10b93b + BitVec.ofNat 64 5))

theorem row10b940 : ScalarRow table 0x10b940 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b940 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b940 2 2 1)

theorem row10b942 : ScalarRow table 0x10b942 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b942 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b942 3 2 0xf)

theorem row10b945 : ScalarRow table 0x10b945 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x32)) (0x10b945 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b945 4 2 (.sib 4 none 0 (.d8 0x32))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b945 4 2 (.sib 4 none 0 (.d8 0x32)))

theorem row10b949 : ScalarRow table 0x10b949 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b949 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b949 3 1 4)

theorem row10b94c : ScalarRow table 0x10b94c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x33)) (0x10b94c + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b94c 4 1 (.sib 4 none 0 (.d8 0x33))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b94c 4 1 (.sib 4 none 0 (.d8 0x33)))

theorem row10b950 : ScalarRow table 0x10b950 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x59)) (0x10b950 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b950 5 1 (.sib 4 none 0 (.d8 0x59))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b950 5 1 (.sib 4 none 0 (.d8 0x59))) (.operand (.sib 4 none 0 (.d8 0x59)) (0x10b950 + BitVec.ofNat 64 5))

theorem row10b955 : ScalarRow table 0x10b955 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b955 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b955 2 2 1)

theorem row10b957 : ScalarRow table 0x10b957 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b957 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b957 3 2 0xf)

theorem row10b95a : ScalarRow table 0x10b95a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x34)) (0x10b95a + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b95a 4 2 (.sib 4 none 0 (.d8 0x34))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b95a 4 2 (.sib 4 none 0 (.d8 0x34)))

theorem row10b95e : ScalarRow table 0x10b95e (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b95e 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b95e 3 1 4)

theorem row10b961 : ScalarRow table 0x10b961 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x35)) (0x10b961 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b961 4 1 (.sib 4 none 0 (.d8 0x35))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b961 4 1 (.sib 4 none 0 (.d8 0x35)))

theorem row10b965 : ScalarRow table 0x10b965 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x58)) (0x10b965 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b965 5 1 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b965 5 1 (.sib 4 none 0 (.d8 0x58))) (.operand (.sib 4 none 0 (.d8 0x58)) (0x10b965 + BitVec.ofNat 64 5))

theorem row10b96a : ScalarRow table 0x10b96a (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b96a 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b96a 2 2 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
