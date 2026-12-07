-- Generated from the linked ECDH RadixDigits instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixDigits.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row10ba30 : ScalarRow table 0x10ba30 (Window.mk .plain .stack 0) .none .none (leaR32Effect 0x10ba30 3 2 (.base 0 (.d8 0x8))) := by
  safe_leaR32_plain0_none_none (leaR32Effect 0x10ba30 3 2 (.base 0 (.d8 0x8)))

theorem row10ba33 : ScalarRow table 0x10ba33 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10ba33 2 6 2) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10ba33 2 6 2)

theorem row10ba35 : ScalarRow table 0x10ba35 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10ba35 4 6 0xf0) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10ba35 4 6 0xf0)

theorem row10ba39 : ScalarRow table 0x10ba39 (Window.mk .plain .stack 0) .none .none (subR8R8Effect 0x10ba39 3 0 6) := by
  safe_subR8R8_plain0_none_none (subR8R8Effect 0x10ba39 3 0 6)

theorem row10ba3c : ScalarRow table 0x10ba3c (Window.mk .write (.operand (.sib 4 (some 1) 0 (.d8 0x6)) (0x10ba3c + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10ba3c 4 0 (.sib 4 (some 1) 0 (.d8 0x6))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10ba3c 4 0 (.sib 4 (some 1) 0 (.d8 0x6)))

theorem row10ba40 : ScalarRow table 0x10ba40 (Window.mk .plain .stack 0) .none .none (sarR8Effect 0x10ba40 3 2 4) := by
  safe_sarR8_plain0_none_none (sarR8Effect 0x10ba40 3 2 4)

theorem row10ba43 : ScalarRow table 0x10ba43 (Window.mk .read (.operand (.sib 4 (some 1) 0 (.d8 0x7)) (0x10ba43 + BitVec.ofNat 64 4)) 1) .none .none (addR8M8Effect 0x10ba43 4 2 (.sib 4 (some 1) 0 (.d8 0x7))) := by
  safe_addR8M8_read1_none_none (addR8M8Effect 0x10ba43 4 2 (.sib 4 (some 1) 0 (.d8 0x7))) (.operand (.sib 4 (some 1) 0 (.d8 0x7)) (0x10ba43 + BitVec.ofNat 64 4))

theorem row10ba47 : ScalarRow table 0x10ba47 (Window.mk .plain .stack 0) .none .none (leaR32Effect 0x10ba47 3 0 (.base 2 (.d8 0x8))) := by
  safe_leaR32_plain0_none_none (leaR32Effect 0x10ba47 3 0 (.base 2 (.d8 0x8)))

theorem row10ba4a : ScalarRow table 0x10ba4a (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10ba4a 2 6 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10ba4a 2 6 0)

theorem row10ba4c : ScalarRow table 0x10ba4c (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10ba4c 4 6 0xf0) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10ba4c 4 6 0xf0)

theorem row10ba50 : ScalarRow table 0x10ba50 (Window.mk .plain .stack 0) .none .none (subR8R8Effect 0x10ba50 3 2 6) := by
  safe_subR8R8_plain0_none_none (subR8R8Effect 0x10ba50 3 2 6)

theorem row10ba53 : ScalarRow table 0x10ba53 (Window.mk .write (.operand (.sib 4 (some 1) 0 (.d8 0x7)) (0x10ba53 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10ba53 4 2 (.sib 4 (some 1) 0 (.d8 0x7))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10ba53 4 2 (.sib 4 (some 1) 0 (.d8 0x7)))

theorem row10ba57 : ScalarRow table 0x10ba57 (Window.mk .plain .stack 0) .none .none (sarR8Effect 0x10ba57 3 0 4) := by
  safe_sarR8_plain0_none_none (sarR8Effect 0x10ba57 3 0 4)

theorem row10ba5a : ScalarRow table 0x10ba5a (Window.mk .read (.operand (.sib 4 (some 1) 0 (.d8 0x8)) (0x10ba5a + BitVec.ofNat 64 4)) 1) .none .none (addR8M8Effect 0x10ba5a 4 0 (.sib 4 (some 1) 0 (.d8 0x8))) := by
  safe_addR8M8_read1_none_none (addR8M8Effect 0x10ba5a 4 0 (.sib 4 (some 1) 0 (.d8 0x8))) (.operand (.sib 4 (some 1) 0 (.d8 0x8)) (0x10ba5a + BitVec.ofNat 64 4))

theorem row10ba5e : ScalarRow table 0x10ba5e (Window.mk .write (.operand (.sib 4 (some 1) 0 (.d8 0x8)) (0x10ba5e + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10ba5e 4 0 (.sib 4 (some 1) 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10ba5e 4 0 (.sib 4 (some 1) 0 (.d8 0x8)))


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
