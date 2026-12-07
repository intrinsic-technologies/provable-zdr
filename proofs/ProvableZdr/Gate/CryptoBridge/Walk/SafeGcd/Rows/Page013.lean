-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111643 : ScalarRow table 0x111643 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111643 14 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111643 14 6)

theorem row111646 : ScalarRow table 0x111646 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111646 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111646 2 1 5)

theorem row111648 : ScalarRow table 0x111648 (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x111648 3 14) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x111648 3 14)

theorem row11164b : ScalarRow table 0x11164b (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11164b 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11164b 2 1 0)

theorem row11164d : ScalarRow table 0x11164d (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x11164d 3 6) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x11164d 3 6)

theorem row111650 : ScalarRow table 0x111650 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111650 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111650 2 1 5)

theorem row111652 : ScalarRow table 0x111652 (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x111652 3 2) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x111652 3 2)

theorem row111655 : ScalarRow table 0x111655 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111655 11 8) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111655 11 8)

theorem row111658 : ScalarRow table 0x111658 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111658 14 7) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111658 14 7)

theorem row11165b : ScalarRow table 0x11165b (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11165b 2 6) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11165b 2 6)

theorem row11165e : ScalarRow table 0x11165e (Window.mk .write (.operand (.base 3 .none) (0x11165e + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x11165e 2 (.base 3 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11165e 2 (.base 3 .none))

theorem row111661 : ScalarRow table 0x111661 (Window.mk .write (.operand (.base 3 (.d8 0x8)) (0x111661 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111661 14 (.base 3 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111661 14 (.base 3 (.d8 0x8)))

theorem row111665 : ScalarRow table 0x111665 (Window.mk .write (.operand (.base 3 (.d8 0x10)) (0x111665 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111665 11 (.base 3 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111665 11 (.base 3 (.d8 0x10)))

theorem row111669 : ScalarRow table 0x111669 (Window.mk .write (.operand (.base 3 (.d8 0x18)) (0x111669 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111669 9 (.base 3 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111669 9 (.base 3 (.d8 0x18)))

theorem row11166d : ScalarRow table 0x11166d (Window.mk .write (.operand (.base 3 (.d8 0x20)) (0x11166d + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x11166d 4 10 (.base 3 (.d8 0x20))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x11166d 4 10 (.base 3 (.d8 0x20)))

theorem row111671 : ScalarRow table 0x111671 (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x111671 4 0x30) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x111671 4 0x30)

theorem row111675 : ScalarRow table 0x111675 (Window.mk .read .stack 8) .none .none (popR64Effect 0x111675 1 3) := by
  safe_popR64_read8_none_none (popR64Effect 0x111675 1 3) .stack

theorem row111676 : ScalarRow table 0x111676 (Window.mk .read .stack 8) .none .none (popR64Effect 0x111676 2 14) := by
  safe_popR64_read8_none_none (popR64Effect 0x111676 2 14) .stack

theorem row111678 : ScalarRow table 0x111678 (Window.mk .read .stack 8) .none .none (popR64Effect 0x111678 1 5) := by
  safe_popR64_read8_none_none (popR64Effect 0x111678 1 5) .stack

theorem row111679 : ScalarRow table 0x111679 (Window.mk .ret .stack 8) .none .none (retEffect) := by
  safe_ret_ret8_none_none (retEffect) .stack

theorem row11167a : ScalarRow table 0x11167a (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x11167a 5 6 0x1b) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x11167a 5 6 0x1b)

theorem row111692 : ScalarRow table 0x111692 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111692 5 6 0x1b) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111692 5 6 0x1b)

theorem row1116aa : ScalarRow table 0x1116aa (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x1116aa 5 7 0x4) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x1116aa 5 7 0x4)

theorem row1116c0 : ScalarRow table 0x1116c0 (Window.mk .write .push 8) .none .none (pushR64Effect 0x1116c0 1 5) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x1116c0 1 5)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
