-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1119cd : ScalarRow table 0x1119cd (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1119cd 6 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1119cd 6 3)

theorem row1119d0 : ScalarRow table 0x1119d0 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x58)) (0x1119d0 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x1119d0 8 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1119d0 8 (.sib 4 none 0 (.d8 0x58))) (.operand (.sib 4 none 0 (.d8 0x58)) (0x1119d0 + BitVec.ofNat 64 5))

theorem row1119d5 : ScalarRow table 0x1119d5 (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x1119d5 6 8) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x1119d5 6 8)

theorem row1119d8 : ScalarRow table 0x1119d8 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x1119d8 4 9 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x1119d8 4 9 63)

theorem row1119dc : ScalarRow table 0x1119dc (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1119dc 9 6) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1119dc 9 6)

theorem row1119df : ScalarRow table 0x1119df (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1119df 6 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1119df 6 3)

theorem row1119e2 : ScalarRow table 0x1119e2 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1119e2 6) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1119e2 6)

theorem row1119e5 : ScalarRow table 0x1119e5 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1119e5 7 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1119e5 7 8)

theorem row1119e8 : ScalarRow table 0x1119e8 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1119e8 7 6) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1119e8 7 6)

theorem row1119eb : ScalarRow table 0x1119eb (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1119eb 6 8) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1119eb 6 8)

theorem row1119ee : ScalarRow table 0x1119ee (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1119ee 6 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1119ee 6 9)

theorem row1119f1 : ScalarRow table 0x1119f1 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1119f1 6 7) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1119f1 6 7)

theorem row1119f4 : ScalarRow table 0x1119f4 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1119f4 4 6 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1119f4 4 6 63)

theorem row1119f8 : ScalarRow table 0x1119f8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1119f8 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1119f8 6 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1119f8 6 (.sib 4 none 0 (.d8 0x10)))

theorem row1119fd : ScalarRow table 0x1119fd (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x1119fd 2 6 6) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x1119fd 2 6 6)

theorem row1119ff : ScalarRow table 0x1119ff (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1119ff + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x1119ff 6 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x1119ff 6 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1119ff + BitVec.ofNat 64 5))

theorem row111a04 : ScalarRow table 0x111a04 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111a04 7 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111a04 7 12)

theorem row111a07 : ScalarRow table 0x111a07 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x60)) (0x111a07 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111a07 14 (.sib 4 none 0 (.d8 0x60))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111a07 14 (.sib 4 none 0 (.d8 0x60))) (.operand (.sib 4 none 0 (.d8 0x60)) (0x111a07 + BitVec.ofNat 64 5))

theorem row111a0c : ScalarRow table 0x111a0c (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x111a0c 7 14) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x111a0c 7 14)

theorem row111a0f : ScalarRow table 0x111a0f (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x111a0f 4 6 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x111a0f 4 6 63)

theorem row111a13 : ScalarRow table 0x111a13 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x111a13 6 7) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x111a13 6 7)

theorem row111a16 : ScalarRow table 0x111a16 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111a16 7 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111a16 7 12)

theorem row111a19 : ScalarRow table 0x111a19 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x111a19 7) := by
  safe_notR64_plain0_none_none (notR64Effect 0x111a19 7)

theorem row111a1c : ScalarRow table 0x111a1c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111a1c 8 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111a1c 8 14)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
