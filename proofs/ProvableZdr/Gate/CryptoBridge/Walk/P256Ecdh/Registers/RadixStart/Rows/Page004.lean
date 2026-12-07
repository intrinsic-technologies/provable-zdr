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
theorem row10b871 : ScalarRow table 0x10b871 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b871 2 6 2) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b871 2 6 2)

theorem row10b873 : ScalarRow table 0x10b873 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b873 4 6 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b873 4 6 0xf)

theorem row10b877 : ScalarRow table 0x10b877 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x1e)) (0x10b877 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x10b877 5 6 (.sib 4 none 0 (.d8 0x1e))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b877 5 6 (.sib 4 none 0 (.d8 0x1e)))

theorem row10b87c : ScalarRow table 0x10b87c (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b87c 3 2 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b87c 3 2 4)

theorem row10b87f : ScalarRow table 0x10b87f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x1f)) (0x10b87f + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b87f 4 2 (.sib 4 none 0 (.d8 0x1f))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b87f 4 2 (.sib 4 none 0 (.d8 0x1f)))

theorem row10b883 : ScalarRow table 0x10b883 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b883 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b883 2 2 1)

theorem row10b885 : ScalarRow table 0x10b885 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b885 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b885 3 2 0xf)

theorem row10b888 : ScalarRow table 0x10b888 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x20)) (0x10b888 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b888 4 2 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b888 4 2 (.sib 4 none 0 (.d8 0x20)))

theorem row10b88c : ScalarRow table 0x10b88c (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b88c 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b88c 3 1 4)

theorem row10b88f : ScalarRow table 0x10b88f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x21)) (0x10b88f + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b88f 4 1 (.sib 4 none 0 (.d8 0x21))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b88f 4 1 (.sib 4 none 0 (.d8 0x21)))

theorem row10b893 : ScalarRow table 0x10b893 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x62)) (0x10b893 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b893 5 1 (.sib 4 none 0 (.d8 0x62))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b893 5 1 (.sib 4 none 0 (.d8 0x62))) (.operand (.sib 4 none 0 (.d8 0x62)) (0x10b893 + BitVec.ofNat 64 5))

theorem row10b898 : ScalarRow table 0x10b898 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b898 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b898 2 2 1)

theorem row10b89a : ScalarRow table 0x10b89a (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b89a 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b89a 3 2 0xf)

theorem row10b89d : ScalarRow table 0x10b89d (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x22)) (0x10b89d + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b89d 4 2 (.sib 4 none 0 (.d8 0x22))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b89d 4 2 (.sib 4 none 0 (.d8 0x22)))

theorem row10b8a1 : ScalarRow table 0x10b8a1 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b8a1 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b8a1 3 1 4)

theorem row10b8a4 : ScalarRow table 0x10b8a4 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x23)) (0x10b8a4 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8a4 4 1 (.sib 4 none 0 (.d8 0x23))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8a4 4 1 (.sib 4 none 0 (.d8 0x23)))

theorem row10b8a8 : ScalarRow table 0x10b8a8 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x61)) (0x10b8a8 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b8a8 5 1 (.sib 4 none 0 (.d8 0x61))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b8a8 5 1 (.sib 4 none 0 (.d8 0x61))) (.operand (.sib 4 none 0 (.d8 0x61)) (0x10b8a8 + BitVec.ofNat 64 5))

theorem row10b8ad : ScalarRow table 0x10b8ad (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b8ad 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b8ad 2 2 1)

theorem row10b8af : ScalarRow table 0x10b8af (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b8af 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b8af 3 2 0xf)

theorem row10b8b2 : ScalarRow table 0x10b8b2 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x24)) (0x10b8b2 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8b2 4 2 (.sib 4 none 0 (.d8 0x24))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8b2 4 2 (.sib 4 none 0 (.d8 0x24)))

theorem row10b8b6 : ScalarRow table 0x10b8b6 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b8b6 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b8b6 3 1 4)

theorem row10b8b9 : ScalarRow table 0x10b8b9 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x25)) (0x10b8b9 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b8b9 4 1 (.sib 4 none 0 (.d8 0x25))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b8b9 4 1 (.sib 4 none 0 (.d8 0x25)))

theorem row10b8bd : ScalarRow table 0x10b8bd (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x60)) (0x10b8bd + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b8bd 5 1 (.sib 4 none 0 (.d8 0x60))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b8bd 5 1 (.sib 4 none 0 (.d8 0x60))) (.operand (.sib 4 none 0 (.d8 0x60)) (0x10b8bd + BitVec.ofNat 64 5))

theorem row10b8c2 : ScalarRow table 0x10b8c2 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b8c2 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b8c2 2 2 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
