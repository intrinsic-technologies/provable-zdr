-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row11155b : ScalarRow table 0x11155b (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11155b 11 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11155b 11 9)

theorem row11155e : ScalarRow table 0x11155e (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11155e 8) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11155e 8)

theorem row111561 : ScalarRow table 0x111561 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111561 8 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111561 8 11)

theorem row111564 : ScalarRow table 0x111564 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111564 8 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111564 8 9)

theorem row111567 : ScalarRow table 0x111567 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111567 + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x111567 3 1 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111567 3 1 (.sib 4 none 0 .none))

theorem row11156a : ScalarRow table 0x11156a (Window.mk .read (.operand (.sib 4 none 0 .none) (0x11156a + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x11156a 5 9 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x11156a 5 9 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x11156a + BitVec.ofNat 64 5))

theorem row11156f : ScalarRow table 0x11156f (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11156f 13 10) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11156f 13 10)

theorem row111572 : ScalarRow table 0x111572 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111572 9) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111572 9)

theorem row111575 : ScalarRow table 0x111575 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111575 9 13) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111575 9 13)

theorem row111578 : ScalarRow table 0x111578 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111578 9 10) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111578 9 10)

theorem row11157b : ScalarRow table 0x11157b (Window.mk .write (.operand (.sib 4 none 0 .none) (0x11157b + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x11157b 3 1 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x11157b 3 1 (.sib 4 none 0 .none))

theorem row11157e : ScalarRow table 0x11157e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11157e 10 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11157e 10 4)

theorem row111581 : ScalarRow table 0x111581 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111581 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111581 5 10 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111581 5 10 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111581 + BitVec.ofNat 64 5))

theorem row111586 : ScalarRow table 0x111586 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111586 2 3) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111586 2 3)

theorem row111589 : ScalarRow table 0x111589 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111589 10) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111589 10)

theorem row11158c : ScalarRow table 0x11158c (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11158c 10 2) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11158c 10 2)

theorem row11158f : ScalarRow table 0x11158f (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11158f 10 3) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11158f 10 3)

theorem row111592 : ScalarRow table 0x111592 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x111592 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111592 2 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111592 2 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x111592 + BitVec.ofNat 64 5))

theorem row111597 : ScalarRow table 0x111597 (Window.mk .plain .stack 0) .none .none (andR8R8Effect 0x111597 2 2 1) := by
  safe_andR8R8_plain0_none_none (andR8R8Effect 0x111597 2 2 1)

theorem row111599 : ScalarRow table 0x111599 (Window.mk .plain .stack 0) .none .none (xorR8Imm8Effect 0x111599 3 1 0x1) := by
  safe_xorR8Imm8_plain0_none_none (xorR8Imm8Effect 0x111599 3 1 0x1)

theorem row11159c : ScalarRow table 0x11159c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x11159c + BitVec.ofNat 64 4)) 1) .none .none (andR8M8Effect 0x11159c 4 1 (.sib 4 none 0 (.d8 0x20))) := by
  safe_andR8M8_read1_none_none (andR8M8Effect 0x11159c 4 1 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x11159c + BitVec.ofNat 64 4))

theorem row1115a0 : ScalarRow table 0x1115a0 (Window.mk .write (.operand (.base 7 .none) (0x1115a0 + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x1115a0 6 (.base 7 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1115a0 6 (.base 7 .none))

theorem row1115a3 : ScalarRow table 0x1115a3 (Window.mk .write (.operand (.base 7 (.d8 0x8)) (0x1115a3 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1115a3 0 (.base 7 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1115a3 0 (.base 7 (.d8 0x8)))

theorem row1115a7 : ScalarRow table 0x1115a7 (Window.mk .write (.operand (.base 7 (.d8 0x10)) (0x1115a7 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x1115a7 8 (.base 7 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1115a7 8 (.base 7 (.d8 0x10)))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
