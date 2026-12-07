-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1115ab : ScalarRow table 0x1115ab (Window.mk .write (.operand (.base 7 (.d8 0x18)) (0x1115ab + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1115ab 9 (.base 7 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1115ab 9 (.base 7 (.d8 0x18)))

theorem row1115af : ScalarRow table 0x1115af (Window.mk .write (.operand (.base 7 (.d8 0x20)) (0x1115af + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1115af 10 (.base 7 (.d8 0x20))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1115af 10 (.base 7 (.d8 0x20)))

theorem row1115b3 : ScalarRow table 0x1115b3 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1115b3 0 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1115b3 0 2)

theorem row1115b6 : ScalarRow table 0x1115b6 (Window.mk .plain .stack 0) .none .none (orR8R8Effect 0x1115b6 2 0 1) := by
  safe_orR8R8_plain0_none_none (orR8R8Effect 0x1115b6 2 0 1)

theorem row1115b8 : ScalarRow table 0x1115b8 (Window.mk .write (.operand (.base 7 (.d8 0x28)) (0x1115b8 + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x1115b8 3 0 (.base 7 (.d8 0x28))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1115b8 3 0 (.base 7 (.d8 0x28)))

theorem row1115bb : ScalarRow table 0x1115bb (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x1115bb 4 0x40) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x1115bb 4 0x40)

theorem row1115bf : ScalarRow table 0x1115bf (Window.mk .read .stack 8) .none .none (popR64Effect 0x1115bf 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x1115bf 1 3) .stack

theorem row1115c0 : ScalarRow table 0x1115c0 (Window.mk .read .stack 8) .none .none (popR64Effect 0x1115c0 2 12) := by
  safe_popR64_read8_none_none (popR64Effect 0x1115c0 2 12) .stack

theorem row1115c2 : ScalarRow table 0x1115c2 (Window.mk .read .stack 8) .none .none (popR64Effect 0x1115c2 2 13) := by
  safe_popR64_read8_none_none (popR64Effect 0x1115c2 2 13) .stack

theorem row1115c4 : ScalarRow table 0x1115c4 (Window.mk .read .stack 8) .none .none (popR64Effect 0x1115c4 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x1115c4 2 14) .stack

theorem row1115c6 : ScalarRow table 0x1115c6 (Window.mk .read .stack 8) .none .none (popR64Effect 0x1115c6 2 15) := by
  safe_popR64_read8_none_none (popR64Effect 0x1115c6 2 15) .stack

theorem row1115c8 : ScalarRow table 0x1115c8 (Window.mk .read .stack 8) .none .none (popR64Effect 0x1115c8 1 5) := by
  safe_popR64_read8_none_none (popR64Effect 0x1115c8 1 5) .stack

theorem row1115c9 : ScalarRow table 0x1115c9 (Window.mk .ret .stack 8) .none .none (retEffect) := by
  safe_ret_ret8_none_none (retEffect) .stack

theorem row1115d0 : ScalarRow table 0x1115d0 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1115d0 1 5) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1115d0 1 5)

theorem row1115d1 : ScalarRow table 0x1115d1 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1115d1 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1115d1 2 14)

theorem row1115d3 : ScalarRow table 0x1115d3 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1115d3 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1115d3 1 3)

theorem row1115d4 : ScalarRow table 0x1115d4 (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x1115d4 4 0x30) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x1115d4 4 0x30)

theorem row1115d8 : ScalarRow table 0x1115d8 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x1115d8 3 5 9) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x1115d8 3 5 9)

theorem row1115db : ScalarRow table 0x1115db (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1115db 3 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1115db 3 7)

theorem row1115de : ScalarRow table 0x1115de (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1115de 7 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1115de 7 4)

theorem row1115e1 : ScalarRow table 0x1115e1 (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x111220) 0x1115e6) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x111220) 0x1115e6)

theorem row1115e6 : ScalarRow table 0x1115e6 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x1115e6 5 0 0x40) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x1115e6 5 0 0x40)

theorem row1115eb : ScalarRow table 0x1115eb (Window.mk .plain .stack 0) .none .none (subR32R32Effect 0x1115eb 2 0 5) := by
  safe_subR32R32_plain0_none_none (subR32R32Effect 0x1115eb 2 0 5)

theorem row1115ed : ScalarRow table 0x1115ed (Window.mk .plain .stack 0) .none .carry (cmpR32Imm8Effect 0x1115ed 3 0 0x40) := by
  safe_cmpR32Imm8_plain0_none_carry (cmpR32Imm8Effect 0x1115ed 3 0 0x40)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
