-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111310 : ScalarRow table 0x111310 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x30)) (0x111310 + BitVec.ofNat 64 5)) 8) .carry .carry (movM64R64Effect 0x111310 14 (.sib 4 none 0 (.d8 0x30))) := by
  safe_movM64R64_write8_carry_carry (movM64R64Effect 0x111310 14 (.sib 4 none 0 (.d8 0x30)))

theorem row111315 : ScalarRow table 0x111315 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x111315 0 5)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x111315 0 5))

theorem row111318 : ScalarRow table 0x111318 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x111318 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x111318 2 0x0))

theorem row11131c : ScalarRow table 0x11131c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x11131c + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x11131c 2 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11131c 2 (.sib 4 none 0 (.d8 0x8)))

theorem row111321 : ScalarRow table 0x111321 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x111321 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111321 2 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111321 2 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x111321 + BitVec.ofNat 64 5))

theorem row111326 : ScalarRow table 0x111326 (Window.mk .read (.operand (.base 11 (.d8 0x20)) (0x111326 + BitVec.ofNat 64 4)) 1) .none .none (xorR8M8Effect 0x111326 4 2 (.base 11 (.d8 0x20))) := by
  safe_xorR8M8_read1_none_none (xorR8M8Effect 0x111326 4 2 (.base 11 (.d8 0x20))) (.operand (.base 11 (.d8 0x20)) (0x111326 + BitVec.ofNat 64 4))

theorem row11132a : ScalarRow table 0x11132a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x18)) (0x11132a + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x11132a 2 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11132a 2 (.sib 4 none 0 (.d8 0x18)))

theorem row11132f : ScalarRow table 0x11132f (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11132f 3 11 2) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11132f 3 11 2)

theorem row111332 : ScalarRow table 0x111332 (Window.mk .plain .stack 0) .none .none (xorR8R8Effect 0x111332 3 11 8) := by
  safe_xorR8R8_plain0_none_none (xorR8R8Effect 0x111332 3 11 8)

theorem row111335 : ScalarRow table 0x111335 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111335 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x111335 5 11 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111335 5 11 (.sib 4 none 0 (.d8 0x10)))

theorem row11133a : ScalarRow table 0x11133a (Window.mk .plain .stack 0) .none .none (xorR8Imm8Effect 0x11133a 4 11 0x1) := by
  safe_xorR8Imm8_plain0_none_none (xorR8Imm8Effect 0x11133a 4 11 0x1)

theorem row11133e : ScalarRow table 0x11133e (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x11133e + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x11133e 14 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11133e 14 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x11133e + BitVec.ofNat 64 5))

theorem row111343 : ScalarRow table 0x111343 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111343 13 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111343 13 14)

theorem row111346 : ScalarRow table 0x111346 (Window.mk .plain .stack 0) .none .carry (negR64Effect 0x111346 13) := by
  safe_negR64_plain0_none_carry (negR64Effect 0x111346 13)

theorem row111349 : ScalarRow table 0x111349 (Window.mk .plain .stack 0) .carry .carry (movR32Imm32Effect 0x111349 5 5 0x0) := by
  safe_movR32Imm32_plain0_carry_carry (movR32Imm32Effect 0x111349 5 5 0x0)

theorem row11134e : ScalarRow table 0x11134e (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11134e 5 15)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11134e 5 15))

theorem row111351 : ScalarRow table 0x111351 (Window.mk .plain .stack 0) .carry .carry (movR32Imm32Effect 0x111351 6 8 0x0) := by
  safe_movR32Imm32_plain0_carry_carry (movR32Imm32Effect 0x111351 6 8 0x0)

theorem row111357 : ScalarRow table 0x111357 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111357 8 6)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x111357 8 6))

theorem row11135a : ScalarRow table 0x11135a (Window.mk .plain .stack 0) .carry .carry (movR32Imm32Effect 0x11135a 5 2 0x0) := by
  safe_movR32Imm32_plain0_carry_carry (movR32Imm32Effect 0x11135a 5 2 0x0)

theorem row11135f : ScalarRow table 0x11135f (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11135f 2 0)) := by
  safe_sbbR64R64_plain0_carry_carry (atFlags StatusFlags.CF (sbbR64R64Effect 0x11135f 2 0))

theorem row111362 : ScalarRow table 0x111362 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111362 + BitVec.ofNat 64 4)) 1) .carry .none (atFlags (condHolds 3) (setccM8Effect 0x111362 4 (.sib 4 none 0 .none))) := by
  safe_setccM8_write1_carry_none (atFlags (condHolds 3) (setccM8Effect 0x111362 4 (.sib 4 none 0 .none)))

theorem row111366 : ScalarRow table 0x111366 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111366 6 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111366 6 4)

theorem row111369 : ScalarRow table 0x111369 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111369 + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x111369 4 6 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111369 4 6 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111369 + BitVec.ofNat 64 4))

theorem row11136d : ScalarRow table 0x11136d (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x38)) (0x11136d + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x11136d 6 (.sib 4 none 0 (.d8 0x38))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11136d 6 (.sib 4 none 0 (.d8 0x38)))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
