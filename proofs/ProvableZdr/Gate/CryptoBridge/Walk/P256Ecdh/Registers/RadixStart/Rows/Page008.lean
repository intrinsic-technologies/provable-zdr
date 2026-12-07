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
theorem row10b9c0 : ScalarRow table 0x10b9c0 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b9c0 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b9c0 3 2 0xf)

theorem row10b9c3 : ScalarRow table 0x10b9c3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3e)) (0x10b9c3 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9c3 4 2 (.sib 4 none 0 (.d8 0x3e))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9c3 4 2 (.sib 4 none 0 (.d8 0x3e)))

theorem row10b9c7 : ScalarRow table 0x10b9c7 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b9c7 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b9c7 3 1 4)

theorem row10b9ca : ScalarRow table 0x10b9ca (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3f)) (0x10b9ca + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9ca 4 1 (.sib 4 none 0 (.d8 0x3f))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9ca 4 1 (.sib 4 none 0 (.d8 0x3f)))

theorem row10b9ce : ScalarRow table 0x10b9ce (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x53)) (0x10b9ce + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b9ce 5 1 (.sib 4 none 0 (.d8 0x53))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b9ce 5 1 (.sib 4 none 0 (.d8 0x53))) (.operand (.sib 4 none 0 (.d8 0x53)) (0x10b9ce + BitVec.ofNat 64 5))

theorem row10b9d3 : ScalarRow table 0x10b9d3 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b9d3 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b9d3 2 2 1)

theorem row10b9d5 : ScalarRow table 0x10b9d5 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b9d5 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b9d5 3 2 0xf)

theorem row10b9d8 : ScalarRow table 0x10b9d8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x40)) (0x10b9d8 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9d8 4 2 (.sib 4 none 0 (.d8 0x40))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9d8 4 2 (.sib 4 none 0 (.d8 0x40)))

theorem row10b9dc : ScalarRow table 0x10b9dc (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b9dc 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b9dc 3 1 4)

theorem row10b9df : ScalarRow table 0x10b9df (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x41)) (0x10b9df + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9df 4 1 (.sib 4 none 0 (.d8 0x41))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9df 4 1 (.sib 4 none 0 (.d8 0x41)))

theorem row10b9e3 : ScalarRow table 0x10b9e3 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x52)) (0x10b9e3 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b9e3 5 1 (.sib 4 none 0 (.d8 0x52))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b9e3 5 1 (.sib 4 none 0 (.d8 0x52))) (.operand (.sib 4 none 0 (.d8 0x52)) (0x10b9e3 + BitVec.ofNat 64 5))

theorem row10b9e8 : ScalarRow table 0x10b9e8 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b9e8 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b9e8 2 2 1)

theorem row10b9ea : ScalarRow table 0x10b9ea (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b9ea 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b9ea 3 2 0xf)

theorem row10b9ed : ScalarRow table 0x10b9ed (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x42)) (0x10b9ed + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9ed 4 2 (.sib 4 none 0 (.d8 0x42))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9ed 4 2 (.sib 4 none 0 (.d8 0x42)))

theorem row10b9f1 : ScalarRow table 0x10b9f1 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10b9f1 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10b9f1 3 1 4)

theorem row10b9f4 : ScalarRow table 0x10b9f4 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x43)) (0x10b9f4 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10b9f4 4 1 (.sib 4 none 0 (.d8 0x43))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10b9f4 4 1 (.sib 4 none 0 (.d8 0x43)))

theorem row10b9f8 : ScalarRow table 0x10b9f8 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x51)) (0x10b9f8 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10b9f8 5 1 (.sib 4 none 0 (.d8 0x51))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10b9f8 5 1 (.sib 4 none 0 (.d8 0x51))) (.operand (.sib 4 none 0 (.d8 0x51)) (0x10b9f8 + BitVec.ofNat 64 5))

theorem row10b9fd : ScalarRow table 0x10b9fd (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10b9fd 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10b9fd 2 2 1)

theorem row10b9ff : ScalarRow table 0x10b9ff (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10b9ff 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10b9ff 3 2 0xf)

theorem row10ba02 : ScalarRow table 0x10ba02 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x44)) (0x10ba02 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10ba02 4 2 (.sib 4 none 0 (.d8 0x44))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10ba02 4 2 (.sib 4 none 0 (.d8 0x44)))

theorem row10ba06 : ScalarRow table 0x10ba06 (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10ba06 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10ba06 3 1 4)

theorem row10ba09 : ScalarRow table 0x10ba09 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x45)) (0x10ba09 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10ba09 4 1 (.sib 4 none 0 (.d8 0x45))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10ba09 4 1 (.sib 4 none 0 (.d8 0x45)))

theorem row10ba0d : ScalarRow table 0x10ba0d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x50)) (0x10ba0d + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x10ba0d 5 1 (.sib 4 none 0 (.d8 0x50))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x10ba0d 5 1 (.sib 4 none 0 (.d8 0x50))) (.operand (.sib 4 none 0 (.d8 0x50)) (0x10ba0d + BitVec.ofNat 64 5))

theorem row10ba12 : ScalarRow table 0x10ba12 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x10ba12 2 2 1) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x10ba12 2 2 1)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
