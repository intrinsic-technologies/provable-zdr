-- Generated from the linked coordinate Montgomery multiplier.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row10900f : ScalarRow table 0x10900f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10900f 6 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10900f 6 0)

theorem row109012 : ScalarRow table 0x109012 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109012 13 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109012 13 2)

theorem row109015 : ScalarRow table 0x109015 (Window.mk .read (.operand (.base 1 (.d8 0x10)) (0x109015 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x109015 2 (.base 1 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x109015 2 (.base 1 (.d8 0x10))) (.operand (.base 1 (.d8 0x10)) (0x109015 + BitVec.ofNat 64 4))

theorem row109019 : ScalarRow table 0x109019 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x28)) (0x109019 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x109019 2 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109019 2 (.sib 4 none 0 (.d8 0x28)))

theorem row10901e : ScalarRow table 0x10901e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10901e 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10901e 0 14)

theorem row109021 : ScalarRow table 0x109021 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x109021 2) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x109021 2)

theorem row109024 : ScalarRow table 0x109024 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109024 12 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109024 12 2)

theorem row109027 : ScalarRow table 0x109027 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109027 3 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109027 3 0)

theorem row10902a : ScalarRow table 0x10902a (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10902a 3 8) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10902a 3 8)

theorem row10902d : ScalarRow table 0x10902d (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10902d 12 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10902d 12 0x0))

theorem row109031 : ScalarRow table 0x109031 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109031 3 5) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109031 3 5)

theorem row109034 : ScalarRow table 0x109034 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109034 12 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109034 12 0x0))

theorem row109038 : ScalarRow table 0x109038 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109038 10 15) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109038 10 15)

theorem row10903b : ScalarRow table 0x10903b (Window.mk .read (.operand (.base 9 (.d8 0x18)) (0x10903b + BitVec.ofNat 64 4)) 8) .carry .carry (movR64M64Effect 0x10903b 8 (.base 9 (.d8 0x18))) := by
  safe_movR64M64_read8_carry_carry (movR64M64Effect 0x10903b 8 (.base 9 (.d8 0x18))) (.operand (.base 9 (.d8 0x18)) (0x10903b + BitVec.ofNat 64 4))

theorem row10903f : ScalarRow table 0x10903f (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10903f 3 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10903f 3 0x0))

theorem row109043 : ScalarRow table 0x109043 (Window.mk .read (.operand (.base 1 (.d8 0x18)) (0x109043 + BitVec.ofNat 64 4)) 8) .carry .carry (movR64M64Effect 0x109043 9 (.base 1 (.d8 0x18))) := by
  safe_movR64M64_read8_carry_carry (movR64M64Effect 0x109043 9 (.base 1 (.d8 0x18))) (.operand (.base 1 (.d8 0x18)) (0x109043 + BitVec.ofNat 64 4))

theorem row109047 : ScalarRow table 0x109047 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x40)) (0x109047 + BitVec.ofNat 64 5)) 8) .carry .carry (movM64R64Effect 0x109047 9 (.sib 4 none 0 (.d8 0x40))) := by
  safe_movM64R64_write8_carry_carry (movM64R64Effect 0x109047 9 (.sib 4 none 0 (.d8 0x40)))

theorem row10904c : ScalarRow table 0x10904c (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10904c 12 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10904c 12 0x0))

theorem row109050 : ScalarRow table 0x109050 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109050 0 11) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109050 0 11)

theorem row109053 : ScalarRow table 0x109053 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x109053 8) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x109053 8)

theorem row109056 : ScalarRow table 0x109056 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109056 11 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109056 11 8)

theorem row109059 : ScalarRow table 0x109059 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x60)) (0x109059 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x109059 8 (.sib 4 none 0 (.d8 0x60))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x109059 8 (.sib 4 none 0 (.d8 0x60)))

theorem row10905e : ScalarRow table 0x10905e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10905e 1 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10905e 1 2)

theorem row109061 : ScalarRow table 0x109061 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109061 8 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109061 8 0)


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
