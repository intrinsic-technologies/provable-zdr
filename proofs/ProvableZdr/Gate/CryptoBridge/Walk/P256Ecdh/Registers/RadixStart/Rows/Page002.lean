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
theorem row10b7c4 : ScalarRow table 0x10b7c4 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b7c4 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b7c4 3 2 0xf)

theorem row10b7c7 : ScalarRow table 0x10b7c7 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xe)) (0x10b7c7 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7c7 4 2 (.sib 4 none 0 (.d8 0xe))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7c7 4 2 (.sib 4 none 0 (.d8 0xe)))

theorem row10b7cb : ScalarRow table 0x10b7cb (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b7cb 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b7cb 3 1 4)

theorem row10b7ce : ScalarRow table 0x10b7ce (Window.mk .write (.operand (.sib 4 none 0 (.d8 0xf)) (0x10b7ce + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7ce 4 1 (.sib 4 none 0 (.d8 0xf))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7ce 4 1 (.sib 4 none 0 (.d8 0xf)))

theorem row10b7d2 : ScalarRow table 0x10b7d2 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x6b)) (0x10b7d2 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b7d2 5 1 (.sib 4 none 0 (.d8 0x6b))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b7d2 5 1 (.sib 4 none 0 (.d8 0x6b))) (.operand (.sib 4 none 0 (.d8 0x6b)) (0x10b7d2 + BitVec.ofNat 64 5))

theorem row10b7d7 : ScalarRow table 0x10b7d7 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b7d7 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b7d7 2 2 1)

theorem row10b7d9 : ScalarRow table 0x10b7d9 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b7d9 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b7d9 3 2 0xf)

theorem row10b7dc : ScalarRow table 0x10b7dc (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x10b7dc + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7dc 4 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7dc 4 2 (.sib 4 none 0 (.d8 0x10)))

theorem row10b7e0 : ScalarRow table 0x10b7e0 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b7e0 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b7e0 3 1 4)

theorem row10b7e3 : ScalarRow table 0x10b7e3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x11)) (0x10b7e3 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7e3 4 1 (.sib 4 none 0 (.d8 0x11))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7e3 4 1 (.sib 4 none 0 (.d8 0x11)))

theorem row10b7e7 : ScalarRow table 0x10b7e7 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x69)) (0x10b7e7 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b7e7 5 1 (.sib 4 none 0 (.d8 0x69))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b7e7 5 1 (.sib 4 none 0 (.d8 0x69))) (.operand (.sib 4 none 0 (.d8 0x69)) (0x10b7e7 + BitVec.ofNat 64 5))

theorem row10b7ec : ScalarRow table 0x10b7ec (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x6a)) (0x10b7ec + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b7ec 5 2 (.sib 4 none 0 (.d8 0x6a))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b7ec 5 2 (.sib 4 none 0 (.d8 0x6a))) (.operand (.sib 4 none 0 (.d8 0x6a)) (0x10b7ec + BitVec.ofNat 64 5))

theorem row10b7f1 : ScalarRow table 0x10b7f1 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b7f1 2 6 2) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b7f1 2 6 2)

theorem row10b7f3 : ScalarRow table 0x10b7f3 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b7f3 4 6 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b7f3 4 6 0xf)

theorem row10b7f7 : ScalarRow table 0x10b7f7 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x12)) (0x10b7f7 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x10b7f7 5 6 (.sib 4 none 0 (.d8 0x12))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7f7 5 6 (.sib 4 none 0 (.d8 0x12)))

theorem row10b7fc : ScalarRow table 0x10b7fc (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b7fc 3 2 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b7fc 3 2 4)

theorem row10b7ff : ScalarRow table 0x10b7ff (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x13)) (0x10b7ff + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b7ff 4 2 (.sib 4 none 0 (.d8 0x13))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b7ff 4 2 (.sib 4 none 0 (.d8 0x13)))

theorem row10b803 : ScalarRow table 0x10b803 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b803 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b803 2 2 1)

theorem row10b805 : ScalarRow table 0x10b805 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b805 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b805 3 2 0xf)

theorem row10b808 : ScalarRow table 0x10b808 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x14)) (0x10b808 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b808 4 2 (.sib 4 none 0 (.d8 0x14))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b808 4 2 (.sib 4 none 0 (.d8 0x14)))

theorem row10b80c : ScalarRow table 0x10b80c (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b80c 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b80c 3 1 4)

theorem row10b80f : ScalarRow table 0x10b80f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x15)) (0x10b80f + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b80f 4 1 (.sib 4 none 0 (.d8 0x15))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b80f 4 1 (.sib 4 none 0 (.d8 0x15)))

theorem row10b813 : ScalarRow table 0x10b813 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x68)) (0x10b813 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b813 5 1 (.sib 4 none 0 (.d8 0x68))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b813 5 1 (.sib 4 none 0 (.d8 0x68))) (.operand (.sib 4 none 0 (.d8 0x68)) (0x10b813 + BitVec.ofNat 64 5))

theorem row10b818 : ScalarRow table 0x10b818 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b818 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b818 2 2 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
