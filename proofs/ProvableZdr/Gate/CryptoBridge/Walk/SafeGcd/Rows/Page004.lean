-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111372 : ScalarRow table 0x111372 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111372 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111372 4 11 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111372 4 11 (.sib 4 none 0 .none))

theorem row111376 : ScalarRow table 0x111376 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111376 6 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111376 6 4)

theorem row111379 : ScalarRow table 0x111379 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111379 13 14) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111379 13 14)

theorem row11137c : ScalarRow table 0x11137c (Window.mk .read (.operand (.sib 4 none 0 .none) (0x11137c + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x11137c 4 6 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x11137c 4 6 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x11137c + BitVec.ofNat 64 4))

theorem row111380 : ScalarRow table 0x111380 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111380 6) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111380 6)

theorem row111383 : ScalarRow table 0x111383 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111383 6 13) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111383 6 13)

theorem row111386 : ScalarRow table 0x111386 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111386 6 14) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111386 6 14)

theorem row111389 : ScalarRow table 0x111389 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111389 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111389 4 11 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111389 4 11 (.sib 4 none 0 .none))

theorem row11138d : ScalarRow table 0x11138d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11138d 14 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11138d 14 4)

theorem row111390 : ScalarRow table 0x111390 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111390 5 15) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111390 5 15)

theorem row111393 : ScalarRow table 0x111393 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111393 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111393 5 13 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111393 5 13 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111393 + BitVec.ofNat 64 5))

theorem row111398 : ScalarRow table 0x111398 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111398 13) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111398 13)

theorem row11139b : ScalarRow table 0x11139b (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11139b 13 5) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11139b 13 5)

theorem row11139e : ScalarRow table 0x11139e (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11139e 13 15) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11139e 13 15)

theorem row1113a1 : ScalarRow table 0x1113a1 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x1113a1 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x1113a1 4 11 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1113a1 4 11 (.sib 4 none 0 .none))

theorem row1113a5 : ScalarRow table 0x1113a5 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1113a5 15 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1113a5 15 14)

theorem row1113a8 : ScalarRow table 0x1113a8 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x30)) (0x1113a8 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x1113a8 14 (.sib 4 none 0 (.d8 0x30))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x1113a8 14 (.sib 4 none 0 (.d8 0x30))) (.operand (.sib 4 none 0 (.d8 0x30)) (0x1113a8 + BitVec.ofNat 64 5))

theorem row1113ad : ScalarRow table 0x1113ad (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1113ad 8 14) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1113ad 8 14)

theorem row1113b0 : ScalarRow table 0x1113b0 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x1113b0 + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x1113b0 4 5 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1113b0 4 5 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x1113b0 + BitVec.ofNat 64 4))

theorem row1113b4 : ScalarRow table 0x1113b4 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1113b4 5) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1113b4 5)

theorem row1113b7 : ScalarRow table 0x1113b7 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1113b7 5 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1113b7 5 8)

theorem row1113ba : ScalarRow table 0x1113ba (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1113ba 5 14) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1113ba 5 14)

theorem row1113bd : ScalarRow table 0x1113bd (Window.mk .write (.operand (.sib 4 none 0 .none) (0x1113bd + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x1113bd 4 11 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1113bd 4 11 (.sib 4 none 0 .none))

theorem row1113c1 : ScalarRow table 0x1113c1 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1113c1 2 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1113c1 2 0)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
