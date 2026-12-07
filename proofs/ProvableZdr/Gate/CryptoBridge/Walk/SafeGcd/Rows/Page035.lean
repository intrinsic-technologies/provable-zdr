-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111f40 : ScalarRow table 0x111f40 (Window.mk .plain .stack 0) .none .none (andR32R32Effect 0x111f40 3 8 0) := by
  safe_andR32R32_plain0_none_none (andR32R32Effect 0x111f40 3 8 0)

theorem row111f43 : ScalarRow table 0x111f43 (Window.mk .plain .stack 0) .none .zero (xorR32Imm8Effect 0x111f43 4 8 0x3e) := by
  safe_xorR32Imm8_plain0_none_zero (xorR32Imm8Effect 0x111f43 4 8 0x3e)

theorem row111f47 : ScalarRow table 0x111f47 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x58)) (0x111f47 + BitVec.ofNat 64 5)) 8) .zero .zero (movR64M64Effect 0x111f47 1 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movR64M64_read8_zero_zero (movR64M64Effect 0x111f47 1 (.sib 4 none 0 (.d8 0x58))) (.operand (.sib 4 none 0 (.d8 0x58)) (0x111f47 + BitVec.ofNat 64 5))

theorem row111f4c : ScalarRow table 0x111f4c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x78)) (0x111f4c + BitVec.ofNat 64 5)) 1) .zero .zero (movzxR32M8Effect 0x111f4c 5 0 (.sib 4 none 0 (.d8 0x78))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x111f4c 5 0 (.sib 4 none 0 (.d8 0x78))) (.operand (.sib 4 none 0 (.d8 0x78)) (0x111f4c + BitVec.ofNat 64 5))

theorem row111f51 : ScalarRow table 0x111f51 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f51 + BitVec.ofNat 64 4)) 1) .zero .zero (movM8R8Effect 0x111f51 4 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_zero_zero (movM8R8Effect 0x111f51 4 0 (.sib 4 none 0 (.d8 0x8)))

theorem row111f55 : ScalarRow table 0x111f55 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f55 + BitVec.ofNat 64 5)) 1) .zero .zero (movzxR32M8Effect 0x111f55 5 2 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x111f55 5 2 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f55 + BitVec.ofNat 64 5))

theorem row111f5a : ScalarRow table 0x111f5a (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x88)) (0x111f5a + BitVec.ofNat 64 8)) 8) .zero .zero (movR64M64Effect 0x111f5a 6 (.sib 4 none 0 (.d32 0x88))) := by
  safe_movR64M64_read8_zero_zero (movR64M64Effect 0x111f5a 6 (.sib 4 none 0 (.d32 0x88))) (.operand (.sib 4 none 0 (.d32 0x88)) (0x111f5a + BitVec.ofNat 64 8))

theorem row111f62 : ScalarRow table 0x111f62 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0xa8)) (0x111f62 + BitVec.ofNat 64 8)) 1) .zero .zero (movzxR32M8Effect 0x111f62 8 0 (.sib 4 none 0 (.d32 0xa8))) := by
  safe_movzxR32M8_read1_zero_zero (movzxR32M8Effect 0x111f62 8 0 (.sib 4 none 0 (.d32 0xa8))) (.operand (.sib 4 none 0 (.d32 0xa8)) (0x111f62 + BitVec.ofNat 64 8))

theorem row111f6a : ScalarRow table 0x111f6a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f6a + BitVec.ofNat 64 4)) 1) .zero .zero (movM8R8Effect 0x111f6a 4 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_zero_zero (movM8R8Effect 0x111f6a 4 0 (.sib 4 none 0 (.d8 0x8)))

theorem row111f6e : ScalarRow table 0x111f6e (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x4)) (0x111f6e + BitVec.ofNat 64 5)) 4) .zero .zero (movM32R32Effect 0x111f6e 8 (.sib 4 none 0 (.d8 0x4))) := by
  safe_movM32R32_write4_zero_zero (movM32R32Effect 0x111f6e 8 (.sib 4 none 0 (.d8 0x4)))

theorem row111f73 : ScalarRow table 0x111f73 (Window.mk .plain .stack 0) .zero .none (jccEffect 0x111f73 6 4 ((0xfffffd47 : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_zero_none (jccEffect 0x111f73 6 4 ((0xfffffd47 : BitVec 32).signExtend 64))

theorem row111f79 : ScalarRow table 0x111f79 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f79 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111f79 5 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111f79 5 0 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f79 + BitVec.ofNat 64 5))

theorem row111f7e : ScalarRow table 0x111f7e (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111f7e 6 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111f7e 6 9)

theorem row111f81 : ScalarRow table 0x111f81 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111f81 7 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111f81 7 6)

theorem row111f84 : ScalarRow table 0x111f84 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111f84 7) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111f84 7)

theorem row111f87 : ScalarRow table 0x111f87 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111f87 7 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111f87 7 6)

theorem row111f8a : ScalarRow table 0x111f8a (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111f8a 0) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111f8a 0)

theorem row111f8d : ScalarRow table 0x111f8d (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111f8d 0 7) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111f8d 0 7)

theorem row111f90 : ScalarRow table 0x111f90 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111f90 0 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111f90 0 6)

theorem row111f93 : ScalarRow table 0x111f93 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111f93 1 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111f93 1 9)

theorem row111f96 : ScalarRow table 0x111f96 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111f96 6 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111f96 6 1)

theorem row111f99 : ScalarRow table 0x111f99 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111f99 6) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111f99 6)

theorem row111f9c : ScalarRow table 0x111f9c (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111f9c 6 1) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111f9c 6 1)

theorem row111f9f : ScalarRow table 0x111f9f (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111f9f 2) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111f9f 2)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
