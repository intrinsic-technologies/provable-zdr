-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111a1f : ScalarRow table 0x111a1f (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111a1f 8 7) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111a1f 8 7)

theorem row111a22 : ScalarRow table 0x111a22 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111a22 7 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111a22 7 14)

theorem row111a25 : ScalarRow table 0x111a25 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111a25 7 6) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111a25 7 6)

theorem row111a28 : ScalarRow table 0x111a28 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111a28 7 8) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111a28 7 8)

theorem row111a2b : ScalarRow table 0x111a2b (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111a2b 4 7 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111a2b 4 7 63)

theorem row111a2f : ScalarRow table 0x111a2f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a2f + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111a2f 7 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111a2f 7 (.sib 4 none 0 (.d8 0x10)))

theorem row111a34 : ScalarRow table 0x111a34 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x111a34 2 7 7) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x111a34 2 7 7)

theorem row111a36 : ScalarRow table 0x111a36 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a36 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x111a36 7 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x111a36 7 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a36 + BitVec.ofNat 64 5))

theorem row111a3b : ScalarRow table 0x111a3b (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111a3b 11 10) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111a3b 11 10)

theorem row111a3e : ScalarRow table 0x111a3e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111a3e 8 11) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111a3e 8 11)

theorem row111a41 : ScalarRow table 0x111a41 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x68)) (0x111a41 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111a41 14 (.sib 4 none 0 (.d8 0x68))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111a41 14 (.sib 4 none 0 (.d8 0x68))) (.operand (.sib 4 none 0 (.d8 0x68)) (0x111a41 + BitVec.ofNat 64 5))

theorem row111a46 : ScalarRow table 0x111a46 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111a46 8 14) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111a46 8 14)

theorem row111a49 : ScalarRow table 0x111a49 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x111a49 4 7 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x111a49 4 7 63)

theorem row111a4d : ScalarRow table 0x111a4d (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x111a4d 7 8) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x111a4d 7 8)

theorem row111a50 : ScalarRow table 0x111a50 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111a50 8 11) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111a50 8 11)

theorem row111a53 : ScalarRow table 0x111a53 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x111a53 8) := by
  safe_notR64_plain0_none_none (notR64Effect 0x111a53 8)

theorem row111a56 : ScalarRow table 0x111a56 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111a56 10 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111a56 10 14)

theorem row111a59 : ScalarRow table 0x111a59 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111a59 10 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111a59 10 8)

theorem row111a5c : ScalarRow table 0x111a5c (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111a5c 8 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111a5c 8 14)

theorem row111a5f : ScalarRow table 0x111a5f (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111a5f 8 7) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111a5f 8 7)

theorem row111a62 : ScalarRow table 0x111a62 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111a62 8 10) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111a62 8 10)

theorem row111a65 : ScalarRow table 0x111a65 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111a65 4 8 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111a65 4 8 63)

theorem row111a69 : ScalarRow table 0x111a69 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a69 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111a69 8 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111a69 8 (.sib 4 none 0 (.d8 0x10)))

theorem row111a6e : ScalarRow table 0x111a6e (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x111a6e 3 8 8) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x111a6e 3 8 8)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
