-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row1120b3 : ScalarRow table 0x1120b3 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1120b3 7 10) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1120b3 7 10)

theorem row1120b6 : ScalarRow table 0x1120b6 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1120b6 14 7) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1120b6 14 7)

theorem row1120b9 : ScalarRow table 0x1120b9 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1120b9 7 6) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1120b9 7 6)

theorem row1120bc : ScalarRow table 0x1120bc (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1120bc 7) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1120bc 7)

theorem row1120bf : ScalarRow table 0x1120bf (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120bf + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1120bf 5 9 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1120bf 5 9 (.sib 4 none 0 (.d8 0x8)))

theorem row1120c4 : ScalarRow table 0x1120c4 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120c4 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x1120c4 6 9 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1120c4 6 9 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120c4 + BitVec.ofNat 64 6))

theorem row1120ca : ScalarRow table 0x1120ca (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1120ca 9) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1120ca 9)

theorem row1120cd : ScalarRow table 0x1120cd (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1120cd 7 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1120cd 7 6)

theorem row1120d0 : ScalarRow table 0x1120d0 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1120d0 7 9) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1120d0 7 9)

theorem row1120d3 : ScalarRow table 0x1120d3 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1120d3 3 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1120d3 3 6)

theorem row1120d6 : ScalarRow table 0x1120d6 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1120d6 7 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1120d6 7 6)

theorem row1120d9 : ScalarRow table 0x1120d9 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x1120d9 3 0 1) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x1120d9 3 0 1)

theorem row1120dc : ScalarRow table 0x1120dc (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1120dc 15 15) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1120dc 15 15)

theorem row1120df : ScalarRow table 0x1120df (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1120df 3 3) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1120df 3 3)

theorem row1120e2 : ScalarRow table 0x1120e2 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120e2 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1120e2 5 8 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1120e2 5 8 (.sib 4 none 0 (.d8 0x8)))

theorem row1120e7 : ScalarRow table 0x1120e7 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120e7 + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1120e7 5 6 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1120e7 5 6 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120e7 + BitVec.ofNat 64 5))

theorem row1120ec : ScalarRow table 0x1120ec (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1120ec 6) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1120ec 6)

theorem row1120ef : ScalarRow table 0x1120ef (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1120ef 6 7) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1120ef 6 7)

theorem row1120f2 : ScalarRow table 0x1120f2 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x1120f2 12 6) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x1120f2 12 6)

theorem row1120f5 : ScalarRow table 0x1120f5 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1120f5 7 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1120f5 7 15)

theorem row1120f8 : ScalarRow table 0x1120f8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1120f8 6 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1120f8 6 3)

theorem row1120fb : ScalarRow table 0x1120fb (Window.mk .plain .stack 0) .none .zero (decR32Effect 0x1120fb 2 1) := by
  safe_decR32_plain0_none_zero (decR32Effect 0x1120fb 2 1)

theorem row1120fd : ScalarRow table 0x1120fd (Window.mk .plain .stack 0) .zero .none (jccEffect 0x1120fd 6 5 ((0xfffffebd : BitVec 32).signExtend 64)) := by
  safe_jcc_plain0_zero_none (jccEffect 0x1120fd 6 5 ((0xfffffebd : BitVec 32).signExtend 64))

theorem row112103 : ScalarRow table 0x112103 (Window.mk .plain .stack 0) .none .none (fun _ => jmpEffect 0x112103 5 ((0xfffffbc9 : BitVec 32).signExtend 64)) := by
  safe_jmp_plain0_none_none (fun _ => jmpEffect 0x112103 5 ((0xfffffbc9 : BitVec 32).signExtend 64))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
