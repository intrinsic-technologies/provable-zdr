-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111720 : ScalarRow table 0x111720 (Window.mk .read (.operand (.base 7 .none) (0x111720 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x111720 0 (.base 7 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111720 0 (.base 7 .none)) (.operand (.base 7 .none) (0x111720 + BitVec.ofNat 64 3))

theorem row111723 : ScalarRow table 0x111723 (Window.mk .read (.operand (.base 7 (.d8 0x8)) (0x111723 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111723 10 (.base 7 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111723 10 (.base 7 (.d8 0x8))) (.operand (.base 7 (.d8 0x8)) (0x111723 + BitVec.ofNat 64 4))

theorem row111727 : ScalarRow table 0x111727 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x50)) (0x111727 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111727 0 (.sib 4 none 0 (.d8 0x50))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111727 0 (.sib 4 none 0 (.d8 0x50)))

theorem row11172c : ScalarRow table 0x11172c (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x11172c 9) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x11172c 9)

theorem row11172f : ScalarRow table 0x11172f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11172f 15 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11172f 15 2)

theorem row111732 : ScalarRow table 0x111732 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111732 14 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111732 14 0)

theorem row111735 : ScalarRow table 0x111735 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x58)) (0x111735 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111735 10 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111735 10 (.sib 4 none 0 (.d8 0x58)))

theorem row11173a : ScalarRow table 0x11173a (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11173a 0 10) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11173a 0 10)

theorem row11173d : ScalarRow table 0x11173d (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x11173d 9) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x11173d 9)

theorem row111740 : ScalarRow table 0x111740 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111740 11 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111740 11 0)

theorem row111743 : ScalarRow table 0x111743 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111743 12 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111743 12 2)

theorem row111746 : ScalarRow table 0x111746 (Window.mk .read (.operand (.base 7 (.d8 0x10)) (0x111746 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111746 0 (.base 7 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111746 0 (.base 7 (.d8 0x10))) (.operand (.base 7 (.d8 0x10)) (0x111746 + BitVec.ofNat 64 4))

theorem row11174a : ScalarRow table 0x11174a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x60)) (0x11174a + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x11174a 0 (.sib 4 none 0 (.d8 0x60))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11174a 0 (.sib 4 none 0 (.d8 0x60)))

theorem row11174f : ScalarRow table 0x11174f (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x11174f 9) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x11174f 9)

theorem row111752 : ScalarRow table 0x111752 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111752 10 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111752 10 0)

theorem row111755 : ScalarRow table 0x111755 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111755 13 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111755 13 2)

theorem row111758 : ScalarRow table 0x111758 (Window.mk .read (.operand (.base 7 (.d8 0x18)) (0x111758 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111758 0 (.base 7 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111758 0 (.base 7 (.d8 0x18))) (.operand (.base 7 (.d8 0x18)) (0x111758 + BitVec.ofNat 64 4))

theorem row11175c : ScalarRow table 0x11175c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x68)) (0x11175c + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x11175c 0 (.sib 4 none 0 (.d8 0x68))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x11175c 0 (.sib 4 none 0 (.d8 0x68)))

theorem row111761 : ScalarRow table 0x111761 (Window.mk .plain .stack 0) .none .none (mulR64Effect 0x111761 9) := by
  safe_mulR64_plain0_none_none (mulR64Effect 0x111761 9)

theorem row111764 : ScalarRow table 0x111764 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x111764 11 15) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x111764 11 15)

theorem row111767 : ScalarRow table 0x111767 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x111767 + BitVec.ofNat 64 5)) 8) .carry .carry (movR64M64Effect 0x111767 7 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movR64M64_read8_carry_carry (movR64M64Effect 0x111767 7 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x111767 + BitVec.ofNat 64 5))

theorem row11176c : ScalarRow table 0x11176c (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x11176c 10 12)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x11176c 10 12))

theorem row11176f : ScalarRow table 0x11176f (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x11176f 0 13)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x11176f 0 13))

theorem row111772 : ScalarRow table 0x111772 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x111772 2 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x111772 2 0x0))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
