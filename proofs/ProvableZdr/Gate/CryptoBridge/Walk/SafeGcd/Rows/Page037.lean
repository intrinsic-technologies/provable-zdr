-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111ffe : ScalarRow table 0x111ffe (Window.mk .plain .stack 0) .none .none (movR32Imm32Effect 0x111ffe 5 2 0x2) := by
  safe_movR32Imm32_plain0_none_none (movR32Imm32Effect 0x111ffe 5 2 0x2)

theorem row112003 : ScalarRow table 0x112003 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x112003 2 5) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x112003 2 5)

theorem row112006 : ScalarRow table 0x112006 (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x112006 5 0x2) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x112006 5 0x2)

theorem row11200a : ScalarRow table 0x11200a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x11200a + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x11200a 5 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x11200a 5 10 (.sib 4 none 0 (.d8 0x8)))

theorem row11200f : ScalarRow table 0x11200f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x11200f + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x11200f 6 15 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x11200f 6 15 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x11200f + BitVec.ofNat 64 6))

theorem row112015 : ScalarRow table 0x112015 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x112015 15) := by
  safe_negR64_plain0_none_none (negR64Effect 0x112015 15)

theorem row112018 : ScalarRow table 0x112018 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112018 2 5) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112018 2 5)

theorem row11201b : ScalarRow table 0x11201b (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11201b 2 15) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11201b 2 15)

theorem row11201e : ScalarRow table 0x11201e (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11201e 5 2) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11201e 5 2)

theorem row112021 : ScalarRow table 0x112021 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112021 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x112021 5 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x112021 5 10 (.sib 4 none 0 (.d8 0x8)))

theorem row112026 : ScalarRow table 0x112026 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112026 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x112026 6 15 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x112026 6 15 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112026 + BitVec.ofNat 64 6))

theorem row11202c : ScalarRow table 0x11202c (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11202c 15) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11202c 15)

theorem row11202f : ScalarRow table 0x11202f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11202f 2 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11202f 2 0)

theorem row112032 : ScalarRow table 0x112032 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112032 2 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112032 2 11)

theorem row112035 : ScalarRow table 0x112035 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112035 2 15) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112035 2 15)

theorem row112038 : ScalarRow table 0x112038 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112038 2 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112038 2 11)

theorem row11203b : ScalarRow table 0x11203b (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x11203b 11 (.sib 3 (some 0) 0 .none)) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x11203b 11 (.sib 3 (some 0) 0 .none))

theorem row11203f : ScalarRow table 0x11203f (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x11203f 0 3) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x11203f 0 3)

theorem row112042 : ScalarRow table 0x112042 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112042 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x112042 5 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x112042 5 10 (.sib 4 none 0 (.d8 0x8)))

theorem row112047 : ScalarRow table 0x112047 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112047 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x112047 5 3 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x112047 5 3 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112047 + BitVec.ofNat 64 5))

theorem row11204c : ScalarRow table 0x11204c (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11204c 3) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11204c 3)

theorem row11204f : ScalarRow table 0x11204f (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11204f 0 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11204f 0 11)

theorem row112052 : ScalarRow table 0x112052 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112052 0 3) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112052 0 3)

theorem row112055 : ScalarRow table 0x112055 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112055 0 11) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112055 0 11)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
