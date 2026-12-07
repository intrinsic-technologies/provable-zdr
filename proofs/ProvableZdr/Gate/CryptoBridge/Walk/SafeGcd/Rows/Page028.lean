-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111baa : ScalarRow table 0x111baa (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x118)) (0x111baa + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111baa 0 (.sib 4 none 0 (.d32 0x118))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111baa 0 (.sib 4 none 0 (.d32 0x118)))

theorem row111bb2 : ScalarRow table 0x111bb2 (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x111bb2 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111bb2 0 (.base 6 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111bb2 0 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x111bb2 + BitVec.ofNat 64 4))

theorem row111bb6 : ScalarRow table 0x111bb6 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x100)) (0x111bb6 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111bb6 0 (.sib 4 none 0 (.d32 0x100))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111bb6 0 (.sib 4 none 0 (.d32 0x100)))

theorem row111bbe : ScalarRow table 0x111bbe (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x111bbe + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111bbe 0 (.base 6 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111bbe 0 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x111bbe + BitVec.ofNat 64 4))

theorem row111bc2 : ScalarRow table 0x111bc2 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x110)) (0x111bc2 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111bc2 0 (.sib 4 none 0 (.d32 0x110))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111bc2 0 (.sib 4 none 0 (.d32 0x110)))

theorem row111bca : ScalarRow table 0x111bca (Window.mk .read (.operand (.base 2 (.d8 0x18)) (0x111bca + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111bca 0 (.base 2 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111bca 0 (.base 2 (.d8 0x18))) (.operand (.base 2 (.d8 0x18)) (0x111bca + BitVec.ofNat 64 4))

theorem row111bce : ScalarRow table 0x111bce (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x70)) (0x111bce + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111bce 0 (.sib 4 none 0 (.d8 0x70))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111bce 0 (.sib 4 none 0 (.d8 0x70)))

theorem row111bd3 : ScalarRow table 0x111bd3 (Window.mk .read (.operand (.base 2 (.d8 0x10)) (0x111bd3 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111bd3 0 (.base 2 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111bd3 0 (.base 2 (.d8 0x10))) (.operand (.base 2 (.d8 0x10)) (0x111bd3 + BitVec.ofNat 64 4))

theorem row111bd7 : ScalarRow table 0x111bd7 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x68)) (0x111bd7 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111bd7 0 (.sib 4 none 0 (.d8 0x68))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111bd7 0 (.sib 4 none 0 (.d8 0x68)))

theorem row111bdc : ScalarRow table 0x111bdc (Window.mk .read (.operand (.base 2 .none) (0x111bdc + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x111bdc 0 (.base 2 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111bdc 0 (.base 2 .none)) (.operand (.base 2 .none) (0x111bdc + BitVec.ofNat 64 3))

theorem row111bdf : ScalarRow table 0x111bdf (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x80)) (0x111bdf + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111bdf 2 (.sib 4 none 0 (.d32 0x80))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111bdf 2 (.sib 4 none 0 (.d32 0x80)))

theorem row111be7 : ScalarRow table 0x111be7 (Window.mk .read (.operand (.base 2 (.d8 0x8)) (0x111be7 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111be7 1 (.base 2 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111be7 1 (.base 2 (.d8 0x8))) (.operand (.base 2 (.d8 0x8)) (0x111be7 + BitVec.ofNat 64 4))

theorem row111beb : ScalarRow table 0x111beb (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x60)) (0x111beb + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111beb 1 (.sib 4 none 0 (.d8 0x60))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111beb 1 (.sib 4 none 0 (.d8 0x60)))

theorem row111bf0 : ScalarRow table 0x111bf0 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x58)) (0x111bf0 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111bf0 0 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111bf0 0 (.sib 4 none 0 (.d8 0x58)))

theorem row111bf5 : ScalarRow table 0x111bf5 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x78)) (0x111bf5 + BitVec.ofNat 64 5)) 1) .none .none (movM8Imm8Effect 0x111bf5 (.sib 4 none 0 (.d8 0x78)) 0x0) := by
  safe_movM8Imm8_write1_none_none (movM8Imm8Effect 0x111bf5 (.sib 4 none 0 (.d8 0x78)) 0x0)

theorem row111bfa : ScalarRow table 0x111bfa (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x111bfa + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111bfa 0 (.base 6 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111bfa 0 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x111bfa + BitVec.ofNat 64 4))

theorem row111bfe : ScalarRow table 0x111bfe (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xa0)) (0x111bfe + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111bfe 0 (.sib 4 none 0 (.d32 0xa0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111bfe 0 (.sib 4 none 0 (.d32 0xa0)))

theorem row111c06 : ScalarRow table 0x111c06 (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x111c06 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111c06 0 (.base 6 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111c06 0 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x111c06 + BitVec.ofNat 64 4))

theorem row111c0a : ScalarRow table 0x111c0a (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x98)) (0x111c0a + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111c0a 0 (.sib 4 none 0 (.d32 0x98))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111c0a 0 (.sib 4 none 0 (.d32 0x98)))

theorem row111c12 : ScalarRow table 0x111c12 (Window.mk .read (.operand (.base 6 .none) (0x111c12 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x111c12 0 (.base 6 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111c12 0 (.base 6 .none)) (.operand (.base 6 .none) (0x111c12 + BitVec.ofNat 64 3))

theorem row111c15 : ScalarRow table 0x111c15 (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x111c15 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111c15 1 (.base 6 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111c15 1 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x111c15 + BitVec.ofNat 64 4))

theorem row111c19 : ScalarRow table 0x111c19 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x90)) (0x111c19 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111c19 1 (.sib 4 none 0 (.d32 0x90))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111c19 1 (.sib 4 none 0 (.d32 0x90)))

theorem row111c21 : ScalarRow table 0x111c21 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x88)) (0x111c21 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111c21 0 (.sib 4 none 0 (.d32 0x88))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111c21 0 (.sib 4 none 0 (.d32 0x88)))

theorem row111c29 : ScalarRow table 0x111c29 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xa8)) (0x111c29 + BitVec.ofNat 64 8)) 1) .none .none (movM8Imm8Effect 0x111c29 (.sib 4 none 0 (.d32 0xa8)) 0x0) := by
  safe_movM8Imm8_write1_none_none (movM8Imm8Effect 0x111c29 (.sib 4 none 0 (.d32 0xa8)) 0x0)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
