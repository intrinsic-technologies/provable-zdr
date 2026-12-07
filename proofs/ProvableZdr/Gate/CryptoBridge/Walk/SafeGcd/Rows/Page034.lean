-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111ec7 : ScalarRow table 0x111ec7 (Window.mk .read (.operand (.base 2 (.d8 0x8)) (0x111ec7 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111ec7 1 (.base 2 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111ec7 1 (.base 2 (.d8 0x8))) (.operand (.base 2 (.d8 0x8)) (0x111ec7 + BitVec.ofNat 64 4))

theorem row111ecb : ScalarRow table 0x111ecb (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xd8)) (0x111ecb + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111ecb 0 (.sib 4 none 0 (.d32 0xd8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111ecb 0 (.sib 4 none 0 (.d32 0xd8)))

theorem row111ed3 : ScalarRow table 0x111ed3 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xe0)) (0x111ed3 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111ed3 1 (.sib 4 none 0 (.d32 0xe0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111ed3 1 (.sib 4 none 0 (.d32 0xe0)))

theorem row111edb : ScalarRow table 0x111edb (Window.mk .read (.operand (.base 2 (.d8 0x10)) (0x111edb + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111edb 0 (.base 2 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111edb 0 (.base 2 (.d8 0x10))) (.operand (.base 2 (.d8 0x10)) (0x111edb + BitVec.ofNat 64 4))

theorem row111edf : ScalarRow table 0x111edf (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xe8)) (0x111edf + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111edf 0 (.sib 4 none 0 (.d32 0xe8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111edf 0 (.sib 4 none 0 (.d32 0xe8)))

theorem row111ee7 : ScalarRow table 0x111ee7 (Window.mk .read (.operand (.base 2 (.d8 0x18)) (0x111ee7 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111ee7 0 (.base 2 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111ee7 0 (.base 2 (.d8 0x18))) (.operand (.base 2 (.d8 0x18)) (0x111ee7 + BitVec.ofNat 64 4))

theorem row111eeb : ScalarRow table 0x111eeb (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xf0)) (0x111eeb + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111eeb 0 (.sib 4 none 0 (.d32 0xf0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111eeb 0 (.sib 4 none 0 (.d32 0xf0)))

theorem row111ef3 : ScalarRow table 0x111ef3 (Window.mk .read (.operand (.base 2 (.d8 0x20)) (0x111ef3 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111ef3 0 (.base 2 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111ef3 0 (.base 2 (.d8 0x20))) (.operand (.base 2 (.d8 0x20)) (0x111ef3 + BitVec.ofNat 64 4))

theorem row111ef7 : ScalarRow table 0x111ef7 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xf8)) (0x111ef7 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111ef7 0 (.sib 4 none 0 (.d32 0xf8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111ef7 0 (.sib 4 none 0 (.d32 0xf8)))

theorem row111eff : ScalarRow table 0x111eff (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x150)) (0x111eff + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111eff 2 (.sib 4 none 0 (.d32 0x150))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111eff 2 (.sib 4 none 0 (.d32 0x150))) (.operand (.sib 4 none 0 (.d32 0x150)) (0x111eff + BitVec.ofNat 64 8))

theorem row111f07 : ScalarRow table 0x111f07 (Window.mk .plain .stack 0) .none .zero (subR32R32Effect 0x111f07 3 2 14) := by
  safe_subR32R32_plain0_none_zero (subR32R32Effect 0x111f07 3 2 14)

theorem row111f0a : ScalarRow table 0x111f0a (Window.mk .plain .stack 0) .zero .zero (movR64Imm64Effect 0x111f0a 9 0x7fffffffffffffff) := by
  safe_movR64Imm64_plain0_zero_zero (movR64Imm64Effect 0x111f0a 9 0x7fffffffffffffff)

theorem row111f14 : ScalarRow table 0x111f14 (Window.mk .plain .stack 0) .zero .none (jccEffect 0x111f14 6 4 ((0x1ee : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_zero_none (jccEffect 0x111f14 6 4 ((0x1ee : BitVec 32).signExtend 64))

theorem row111f1a : ScalarRow table 0x111f1a (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111f1a 2 0 2) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111f1a 2 0 2)

theorem row111f1c : ScalarRow table 0x111f1c (Window.mk .plain .stack 0) .none .none (notR32Effect 0x111f1c 2 0) := by
  safe_notR32_plain0_none_none (notR32Effect 0x111f1c 2 0)

theorem row111f1e : ScalarRow table 0x111f1e (Window.mk .plain .stack 0) .none .none (leaR32Effect 0x111f1e 3 1 (.base 2 (.d8 0xc2))) := by
  safe_leaR32_plain0_none_none (leaR32Effect 0x111f1e 3 1 (.base 2 (.d8 0xc2)))

theorem row111f21 : ScalarRow table 0x111f21 (Window.mk .plain .stack 0) .none .none (andR32R32Effect 0x111f21 2 1 0) := by
  safe_andR32R32_plain0_none_none (andR32R32Effect 0x111f21 2 1 0)

theorem row111f23 : ScalarRow table 0x111f23 (Window.mk .plain .stack 0) .none .none (shrR32Effect 0x111f23 3 1 31) := by
  safe_shrR32_plain0_none_none (shrR32Effect 0x111f23 3 1 31)

theorem row111f26 : ScalarRow table 0x111f26 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f26 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111f26 4 1 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111f26 4 1 (.sib 4 none 0 (.d8 0x8)))

theorem row111f2a : ScalarRow table 0x111f2a (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f2a + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111f2a 5 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111f2a 5 0 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111f2a + BitVec.ofNat 64 5))

theorem row111f2f : ScalarRow table 0x111f2f (Window.mk .plain .stack 0) .none .none (negR32Effect 0x111f2f 2 0) := by
  safe_negR32_plain0_none_none (negR32Effect 0x111f2f 2 0)

theorem row111f31 : ScalarRow table 0x111f31 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x150)) (0x111f31 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111f31 2 (.sib 4 none 0 (.d32 0x150))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111f31 2 (.sib 4 none 0 (.d32 0x150)))

theorem row111f39 : ScalarRow table 0x111f39 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111f39 3 8 2) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111f39 3 8 2)

theorem row111f3c : ScalarRow table 0x111f3c (Window.mk .plain .stack 0) .none .none (xorR32Imm8Effect 0x111f3c 4 8 0x3e) := by
  safe_xorR32Imm8_plain0_none_none (xorR32Imm8Effect 0x111f3c 4 8 0x3e)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
