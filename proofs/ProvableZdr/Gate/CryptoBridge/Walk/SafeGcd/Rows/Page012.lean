-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1115f0 : ScalarRow table 0x1115f0 (Window.mk .plain .stack 0) .carry .none (jccEffect 0x1115f0 6 3 ((0x9c : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_carry_none (jccEffect 0x1115f0 6 3 ((0x9c : BitVec 32).signExtend 64))

theorem row1115f6 : ScalarRow table 0x1115f6 (Window.mk .plain .stack 0) .none .carry (cmpR32Imm8Effect 0x1115f6 3 5 0x40) := by
  safe_cmpR32Imm8_plain0_none_carry (cmpR32Imm8Effect 0x1115f6 3 5 0x40)

theorem row1115f9 : ScalarRow table 0x1115f9 (Window.mk .plain .stack 0) .carry .none (jccEffect 0x1115f9 2 3 ((0x7f : BitVec 8).signExtend 64)) := by
  safe_jcc_plain0_carry_none (jccEffect 0x1115f9 2 3 ((0x7f : BitVec 8).signExtend 64))

theorem row1115fb : ScalarRow table 0x1115fb (Window.mk .plain .stack 0) .none .zero (testR32R32Effect 0x1115fb 2 5 5) := by
  safe_testR32R32_plain0_none_zero (testR32R32Effect 0x1115fb 2 5 5)

theorem row1115fd : ScalarRow table 0x1115fd (Window.mk .plain .stack 0) .zero .none (jccEffect 0x1115fd 6 4 ((0xa7 : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_zero_none (jccEffect 0x1115fd 6 4 ((0xa7 : BitVec 32).signExtend 64))

theorem row111603 : ScalarRow table 0x111603 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111603 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111603 2 (.sib 4 none 0 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111603 2 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111603 + BitVec.ofNat 64 4))

theorem row111607 : ScalarRow table 0x111607 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111607 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111607 6 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111607 6 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111607 + BitVec.ofNat 64 5))

theorem row11160c : ScalarRow table 0x11160c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x11160c + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x11160c 7 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11160c 7 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x11160c + BitVec.ofNat 64 5))

theorem row111611 : ScalarRow table 0x111611 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x111611 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111611 8 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111611 8 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x111611 + BitVec.ofNat 64 5))

theorem row111616 : ScalarRow table 0x111616 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x111616 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111616 11 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111616 11 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x111616 + BitVec.ofNat 64 5))

theorem row11161b : ScalarRow table 0x11161b (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11161b 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11161b 2 1 0)

theorem row11161d : ScalarRow table 0x11161d (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x11161d 3 11) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x11161d 3 11)

theorem row111620 : ScalarRow table 0x111620 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111620 9 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111620 9 8)

theorem row111623 : ScalarRow table 0x111623 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111623 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111623 2 1 5)

theorem row111625 : ScalarRow table 0x111625 (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x111625 3 9) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x111625 3 9)

theorem row111628 : ScalarRow table 0x111628 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111628 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111628 2 1 0)

theorem row11162a : ScalarRow table 0x11162a (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x11162a 3 8) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x11162a 3 8)

theorem row11162d : ScalarRow table 0x11162d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x11162d + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x11162d 6 10 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x11162d 6 10 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x11162d + BitVec.ofNat 64 6))

theorem row111633 : ScalarRow table 0x111633 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111633 9 11) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111633 9 11)

theorem row111636 : ScalarRow table 0x111636 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111636 11 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111636 11 7)

theorem row111639 : ScalarRow table 0x111639 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111639 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111639 2 1 5)

theorem row11163b : ScalarRow table 0x11163b (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x11163b 3 11) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x11163b 3 11)

theorem row11163e : ScalarRow table 0x11163e (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11163e 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11163e 2 1 0)

theorem row111640 : ScalarRow table 0x111640 (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x111640 3 7) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x111640 3 7)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
