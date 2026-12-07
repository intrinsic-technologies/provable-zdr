-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111464 : ScalarRow table 0x111464 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111464 2 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111464 2 3)

theorem row111467 : ScalarRow table 0x111467 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111467 2 15) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111467 2 15)

theorem row11146a : ScalarRow table 0x11146a (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x11146a 4 10 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x11146a 4 10 63)

theorem row11146e : ScalarRow table 0x11146e (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x11146e 10 2) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x11146e 10 2)

theorem row111471 : ScalarRow table 0x111471 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x111471 3) := by
  safe_notR64_plain0_none_none (notR64Effect 0x111471 3)

theorem row111474 : ScalarRow table 0x111474 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111474 2 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111474 2 15)

theorem row111477 : ScalarRow table 0x111477 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111477 2 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111477 2 3)

theorem row11147a : ScalarRow table 0x11147a (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x11147a 3 15) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x11147a 3 15)

theorem row11147d : ScalarRow table 0x11147d (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11147d 3 10) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11147d 3 10)

theorem row111480 : ScalarRow table 0x111480 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111480 3 2) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111480 3 2)

theorem row111483 : ScalarRow table 0x111483 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111483 4 3 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111483 4 3 63)

theorem row111487 : ScalarRow table 0x111487 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111487 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111487 3 (.sib 4 none 0 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111487 3 (.sib 4 none 0 .none))

theorem row11148b : ScalarRow table 0x11148b (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x11148b 2 3 3) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x11148b 2 3 3)

theorem row11148d : ScalarRow table 0x11148d (Window.mk .read (.operand (.sib 4 none 0 .none) (0x11148d + BitVec.ofNat 64 4)) 8) .none .none (subR64M64Effect 0x11148d 3 (.sib 4 none 0 .none)) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x11148d 3 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x11148d + BitVec.ofNat 64 4))

theorem row111491 : ScalarRow table 0x111491 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x38)) (0x111491 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111491 11 (.sib 4 none 0 (.d8 0x38))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111491 11 (.sib 4 none 0 (.d8 0x38))) (.operand (.sib 4 none 0 (.d8 0x38)) (0x111491 + BitVec.ofNat 64 5))

theorem row111496 : ScalarRow table 0x111496 (Window.mk .plain .stack 0) .none .none (andR32Imm8Effect 0x111496 4 11 0x1) := by
  safe_andR32Imm8_plain0_none_none (andR32Imm8Effect 0x111496 4 11 0x1)

theorem row11149a : ScalarRow table 0x11149a (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x11149a + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x11149a 6 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11149a 6 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x11149a + BitVec.ofNat 64 5))

theorem row11149f : ScalarRow table 0x11149f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11149f 2 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11149f 2 6)

theorem row1114a2 : ScalarRow table 0x1114a2 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1114a2 2) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1114a2 2)

theorem row1114a5 : ScalarRow table 0x1114a5 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1114a5 2 11) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1114a5 2 11)

theorem row1114a8 : ScalarRow table 0x1114a8 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1114a8 2 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1114a8 2 6)

theorem row1114ab : ScalarRow table 0x1114ab (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1114ab 14) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1114ab 14)

theorem row1114ae : ScalarRow table 0x1114ae (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1114ae 14 2) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1114ae 14 2)

theorem row1114b1 : ScalarRow table 0x1114b1 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1114b1 14 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1114b1 14 6)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
