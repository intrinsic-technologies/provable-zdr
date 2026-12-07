-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111ad0 : ScalarRow table 0x111ad0 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111ad0 8 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111ad0 8 0)

theorem row111ad3 : ScalarRow table 0x111ad3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111ad3 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111ad3 4 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111ad3 4 1 (.sib 4 none 0 (.d8 0x10)))

theorem row111ad7 : ScalarRow table 0x111ad7 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111ad7 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111ad7 5 0 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111ad7 5 0 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111ad7 + BitVec.ofNat 64 5))

theorem row111adc : ScalarRow table 0x111adc (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111adc 3 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111adc 3 9)

theorem row111adf : ScalarRow table 0x111adf (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111adf 0) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111adf 0)

theorem row111ae2 : ScalarRow table 0x111ae2 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111ae2 0 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111ae2 0 3)

theorem row111ae5 : ScalarRow table 0x111ae5 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111ae5 0 9) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111ae5 0 9)

theorem row111ae8 : ScalarRow table 0x111ae8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111ae8 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111ae8 4 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111ae8 4 1 (.sib 4 none 0 (.d8 0x10)))

theorem row111aec : ScalarRow table 0x111aec (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111aec + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111aec 5 2 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111aec 5 2 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111aec + BitVec.ofNat 64 5))

theorem row111af1 : ScalarRow table 0x111af1 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111af1 12 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111af1 12 6)

theorem row111af4 : ScalarRow table 0x111af4 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111af4 2) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111af4 2)

theorem row111af7 : ScalarRow table 0x111af7 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111af7 2 12) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111af7 2 12)

theorem row111afa : ScalarRow table 0x111afa (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111afa 2 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111afa 2 6)

theorem row111afd : ScalarRow table 0x111afd (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111afd + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111afd 4 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111afd 4 1 (.sib 4 none 0 (.d8 0x10)))

theorem row111b01 : ScalarRow table 0x111b01 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111b01 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111b01 5 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111b01 5 1 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111b01 + BitVec.ofNat 64 5))

theorem row111b06 : ScalarRow table 0x111b06 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111b06 11 7) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111b06 11 7)

theorem row111b09 : ScalarRow table 0x111b09 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111b09 1) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111b09 1)

theorem row111b0c : ScalarRow table 0x111b0c (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111b0c 1 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111b0c 1 11)

theorem row111b0f : ScalarRow table 0x111b0f (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111b0f 1 7) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111b0f 1 7)

theorem row111b12 : ScalarRow table 0x111b12 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x70)) (0x111b12 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111b12 6 (.sib 4 none 0 (.d8 0x70))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111b12 6 (.sib 4 none 0 (.d8 0x70))) (.operand (.sib 4 none 0 (.d8 0x70)) (0x111b12 + BitVec.ofNat 64 5))

theorem row111b17 : ScalarRow table 0x111b17 (Window.mk .write (.operand (.base 6 .none) (0x111b17 + BitVec.ofNat 64 3)) 8) .none .none (movM64R64Effect 0x111b17 8 (.base 6 .none)) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111b17 8 (.base 6 .none))

theorem row111b1a : ScalarRow table 0x111b1a (Window.mk .write (.operand (.base 6 (.d8 0x8)) (0x111b1a + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111b1a 0 (.base 6 (.d8 0x8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111b1a 0 (.base 6 (.d8 0x8)))

theorem row111b1e : ScalarRow table 0x111b1e (Window.mk .write (.operand (.base 6 (.d8 0x10)) (0x111b1e + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111b1e 2 (.base 6 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111b1e 2 (.base 6 (.d8 0x10)))

theorem row111b22 : ScalarRow table 0x111b22 (Window.mk .write (.operand (.base 6 (.d8 0x18)) (0x111b22 + BitVec.ofNat 64 4)) 8) .none .none (movM64R64Effect 0x111b22 1 (.base 6 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111b22 1 (.base 6 (.d8 0x18)))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
