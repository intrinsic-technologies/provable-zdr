-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111fa2 : ScalarRow table 0x111fa2 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111fa2 2 6) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111fa2 2 6)

theorem row111fa5 : ScalarRow table 0x111fa5 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111fa5 2 1) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111fa5 2 1)

theorem row111fa8 : ScalarRow table 0x111fa8 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111fa8 5 7 0x1) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111fa8 5 7 0x1)

theorem row111fad : ScalarRow table 0x111fad (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111fad 3 1 8) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111fad 3 1 8)

theorem row111fb0 : ScalarRow table 0x111fb0 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x111fb0 2 6 6) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x111fb0 2 6 6)

theorem row111fb2 : ScalarRow table 0x111fb2 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x111fb2 3 14 14) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x111fb2 3 14 14)

theorem row111fb5 : ScalarRow table 0x111fb5 (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111fb5 6 12 0x1) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111fb5 6 12 0x1)

theorem row111fbb : ScalarRow table 0x111fbb (Window.mk .plain .stack 0) .none .none (fun _ => nopEffect 0x111fbb 5) := by
  safe_nop_plain0_none_none (fun _ => nopEffect 0x111fbb 5)

theorem row111fc0 : ScalarRow table 0x111fc0 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111fc0 11 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111fc0 11 2)

theorem row111fc3 : ScalarRow table 0x111fc3 (Window.mk .plain .stack 0) .none .none (movR64Imm64Effect 0x111fc3 2 0x7fffffffffffffff) := by
  safe_movR64Imm64_plain0_none_none (movR64Imm64Effect 0x111fc3 2 0x7fffffffffffffff)

theorem row111fcd : ScalarRow table 0x111fcd (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111fcd 9 (.base 2 (.d8 0x1))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111fcd 9 (.base 2 (.d8 0x1)))

theorem row111fd1 : ScalarRow table 0x111fd1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111fd1 2 5) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111fd1 2 5)

theorem row111fd4 : ScalarRow table 0x111fd4 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111fd4 2 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111fd4 2 9)

theorem row111fd7 : ScalarRow table 0x111fd7 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111fd7 9 2) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111fd7 9 2)

theorem row111fda : ScalarRow table 0x111fda (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111fda 9 2) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111fda 9 2)

theorem row111fdd : ScalarRow table 0x111fdd (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111fdd 4 9 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111fdd 4 9 63)

theorem row111fe1 : ScalarRow table 0x111fe1 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111fe1 3 8 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111fe1 3 8 0)

theorem row111fe4 : ScalarRow table 0x111fe4 (Window.mk .plain .stack 0) .none .none (andR8Imm8Effect 0x111fe4 4 8 0x1) := by
  safe_andR8Imm8_plain0_none_none (andR8Imm8Effect 0x111fe4 4 8 0x1)

theorem row111fe8 : ScalarRow table 0x111fe8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x111fe8 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x111fe8 5 8 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111fe8 5 8 (.sib 4 none 0 (.d8 0x8)))

theorem row111fed : ScalarRow table 0x111fed (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111fed + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111fed 5 3 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111fed 5 3 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111fed + BitVec.ofNat 64 5))

theorem row111ff2 : ScalarRow table 0x111ff2 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111ff2 3) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111ff2 3)

theorem row111ff5 : ScalarRow table 0x111ff5 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111ff5 3 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111ff5 3 11)

theorem row111ff8 : ScalarRow table 0x111ff8 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111ff8 3 10 9) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111ff8 3 10 9)

theorem row111ffb : ScalarRow table 0x111ffb (Window.mk .plain .stack 0) .none .none (andR8R8Effect 0x111ffb 3 10 0) := by
  safe_andR8R8_plain0_none_none (andR8R8Effect 0x111ffb 3 10 0)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
