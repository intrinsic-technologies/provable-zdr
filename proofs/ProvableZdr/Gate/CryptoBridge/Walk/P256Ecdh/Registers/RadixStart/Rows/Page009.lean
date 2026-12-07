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
theorem row10ba14 : ScalarRow table 0x10ba14 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x10ba14 3 2 0xf) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x10ba14 3 2 0xf)

theorem row10ba17 : ScalarRow table 0x10ba17 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x46)) (0x10ba17 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10ba17 4 2 (.sib 4 none 0 (.d8 0x46))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10ba17 4 2 (.sib 4 none 0 (.d8 0x46)))

theorem row10ba1b : ScalarRow table 0x10ba1b (Window.mk .plain .stack 0) .none .none (shrR8Effect 0x10ba1b 3 1 4) := by
  safe_shrR8_plain0_none_none (shrR8Effect 0x10ba1b 3 1 4)

theorem row10ba1e : ScalarRow table 0x10ba1e (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x47)) (0x10ba1e + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x10ba1e 4 1 (.sib 4 none 0 (.d8 0x47))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x10ba1e 4 1 (.sib 4 none 0 (.d8 0x47)))

theorem row10ba22 : ScalarRow table 0x10ba22 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x10ba22 5 1 0x2) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x10ba22 5 1 0x2)

theorem row10ba27 : ScalarRow table 0x10ba27 (Window.mk .plain .stack 0) .none .none (fun _ => nopEffect 0x10ba27 9) := by
  safe_nop_plain0_none_none (fun _ => nopEffect 0x10ba27 9)


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
