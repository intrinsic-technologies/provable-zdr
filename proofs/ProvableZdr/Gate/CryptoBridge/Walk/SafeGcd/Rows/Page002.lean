-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1112b5 : ScalarRow table 0x1112b5 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x1112b5 9 14) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x1112b5 9 14)

theorem row1112b8 : ScalarRow table 0x1112b8 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1112b8 12 15)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1112b8 12 15))

theorem row1112bb : ScalarRow table 0x1112bb (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1112bb 3 5)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x1112bb 3 5))

theorem row1112be : ScalarRow table 0x1112be (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1112be 1 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x1112be 1 0x0))

theorem row1112c2 : ScalarRow table 0x1112c2 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112c2 0 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112c2 0 13)

theorem row1112c5 : ScalarRow table 0x1112c5 (Window.mk .read (.operand (.base 11 .none) (0x1112c5 + BitVec.ofNat 64 3)) 8) .none .none (mulM64Effect 0x1112c5 3 (.base 11 .none)) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1112c5 3 (.base 11 .none)) (.operand (.base 11 .none) (0x1112c5 + BitVec.ofNat 64 3))

theorem row1112c8 : ScalarRow table 0x1112c8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1112c8 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1112c8 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1112c8 2 (.sib 4 none 0 (.d8 0x10)))

theorem row1112cd : ScalarRow table 0x1112cd (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x28)) (0x1112cd + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1112cd 0 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1112cd 0 (.sib 4 none 0 (.d8 0x28)))

theorem row1112d2 : ScalarRow table 0x1112d2 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112d2 0 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112d2 0 13)

theorem row1112d5 : ScalarRow table 0x1112d5 (Window.mk .read (.operand (.base 11 (.d8 0x8)) (0x1112d5 + BitVec.ofNat 64 4)) 8) .none .none (mulM64Effect 0x1112d5 4 (.base 11 (.d8 0x8))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1112d5 4 (.base 11 (.d8 0x8))) (.operand (.base 11 (.d8 0x8)) (0x1112d5 + BitVec.ofNat 64 4))

theorem row1112d9 : ScalarRow table 0x1112d9 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1112d9 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1112d9 2 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1112d9 2 (.sib 4 none 0 (.d8 0x8)))

theorem row1112de : ScalarRow table 0x1112de (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112de 15 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112de 15 0)

theorem row1112e1 : ScalarRow table 0x1112e1 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112e1 0 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112e1 0 13)

theorem row1112e4 : ScalarRow table 0x1112e4 (Window.mk .read (.operand (.base 11 (.d8 0x10)) (0x1112e4 + BitVec.ofNat 64 4)) 8) .none .none (mulM64Effect 0x1112e4 4 (.base 11 (.d8 0x10))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1112e4 4 (.base 11 (.d8 0x10))) (.operand (.base 11 (.d8 0x10)) (0x1112e4 + BitVec.ofNat 64 4))

theorem row1112e8 : ScalarRow table 0x1112e8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112e8 14 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112e8 14 0)

theorem row1112eb : ScalarRow table 0x1112eb (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112eb 5 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112eb 5 2)

theorem row1112ee : ScalarRow table 0x1112ee (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x1112ee + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x1112ee 8 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1112ee 8 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x1112ee + BitVec.ofNat 64 5))

theorem row1112f3 : ScalarRow table 0x1112f3 (Window.mk .read (.operand (.base 6 (.d8 0x20)) (0x1112f3 + BitVec.ofNat 64 4)) 1) .none .none (xorR8M8Effect 0x1112f3 4 8 (.base 6 (.d8 0x20))) := by
  safe_xorR8M8_read1_none_none (xorR8M8Effect 0x1112f3 4 8 (.base 6 (.d8 0x20))) (.operand (.base 6 (.d8 0x20)) (0x1112f3 + BitVec.ofNat 64 4))

theorem row1112f7 : ScalarRow table 0x1112f7 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x20)) (0x1112f7 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1112f7 8 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1112f7 8 (.sib 4 none 0 (.d8 0x20)))

theorem row1112fc : ScalarRow table 0x1112fc (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112fc 0 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112fc 0 13)

theorem row1112ff : ScalarRow table 0x1112ff (Window.mk .read (.operand (.base 11 (.d8 0x18)) (0x1112ff + BitVec.ofNat 64 4)) 8) .none .none (mulM64Effect 0x1112ff 4 (.base 11 (.d8 0x18))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1112ff 4 (.base 11 (.d8 0x18))) (.operand (.base 11 (.d8 0x18)) (0x1112ff + BitVec.ofNat 64 4))

theorem row111303 : ScalarRow table 0x111303 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111303 + BitVec.ofNat 64 5)) 8) .none .carry (addR64M64Effect 0x111303 15 (.sib 4 none 0 (.d8 0x10))) := by
  safe_addR64M64_read8_none_carry (addR64M64Effect 0x111303 15 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111303 + BitVec.ofNat 64 5))

theorem row111308 : ScalarRow table 0x111308 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111308 + BitVec.ofNat 64 5)) 8) .carry .carry (atFlags StatusFlags.CF (adcR64M64Effect 0x111308 14 (.sib 4 none 0 (.d8 0x8)))) := by
  safe_adcR64M64_read8_carry_carry (atFlags StatusFlags.CF (adcR64M64Effect 0x111308 14 (.sib 4 none 0 (.d8 0x8)))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111308 + BitVec.ofNat 64 5))

theorem row11130d : ScalarRow table 0x11130d (Window.mk .plain .stack 0) .carry .carry (movR64R64Effect 0x11130d 6 14) := by
  safe_movR64R64_plain0_carry_carry (movR64R64Effect 0x11130d 6 14)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
