-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row112058 : ScalarRow table 0x112058 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x112058 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x112058 5 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x112058 5 10 (.sib 4 none 0 (.d8 0x8)))

theorem row11205d : ScalarRow table 0x11205d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x11205d + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x11205d 6 11 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x11205d 6 11 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x11205d + BitVec.ofNat 64 6))

theorem row112063 : ScalarRow table 0x112063 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x112063 11) := by
  safe_negR64_plain0_none_none (negR64Effect 0x112063 11)

theorem row112066 : ScalarRow table 0x112066 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112066 15 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112066 15 14)

theorem row112069 : ScalarRow table 0x112069 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112069 15 7) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112069 15 7)

theorem row11206c : ScalarRow table 0x11206c (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11206c 15 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11206c 15 11)

theorem row11206f : ScalarRow table 0x11206f (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x11206f + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x11206f 5 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x11206f 5 10 (.sib 4 none 0 (.d8 0x8)))

theorem row112074 : ScalarRow table 0x112074 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112074 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x112074 6 10 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x112074 6 10 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112074 + BitVec.ofNat 64 6))

theorem row11207a : ScalarRow table 0x11207a (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11207a 10) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11207a 10)

theorem row11207d : ScalarRow table 0x11207d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11207d 3 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11207d 3 12)

theorem row112080 : ScalarRow table 0x112080 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x112080 3 6) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x112080 3 6)

theorem row112083 : ScalarRow table 0x112083 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x112083 3 10) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x112083 3 10)

theorem row112086 : ScalarRow table 0x112086 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x112086 10 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x112086 10 7)

theorem row112089 : ScalarRow table 0x112089 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x112089 10) := by
  safe_negR64_plain0_none_none (negR64Effect 0x112089 10)

theorem row11208c : ScalarRow table 0x11208c (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x11208c + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x11208c 5 9 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x11208c 5 9 (.sib 4 none 0 (.d8 0x8)))

theorem row112091 : ScalarRow table 0x112091 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x112091 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x112091 6 11 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x112091 6 11 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x112091 + BitVec.ofNat 64 6))

theorem row112097 : ScalarRow table 0x112097 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x112097 11) := by
  safe_negR64_plain0_none_none (negR64Effect 0x112097 11)

theorem row11209a : ScalarRow table 0x11209a (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11209a 10 7) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11209a 10 7)

theorem row11209d : ScalarRow table 0x11209d (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x11209d 10 11) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x11209d 10 11)

theorem row1120a0 : ScalarRow table 0x1120a0 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1120a0 15 7) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1120a0 15 7)

theorem row1120a3 : ScalarRow table 0x1120a3 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1120a3 10 7) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1120a3 10 7)

theorem row1120a6 : ScalarRow table 0x1120a6 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120a6 + BitVec.ofNat 64 5)) 1) .none .none (movM8R8Effect 0x1120a6 5 8 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x1120a6 5 8 (.sib 4 none 0 (.d8 0x8)))

theorem row1120ab : ScalarRow table 0x1120ab (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120ab + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x1120ab 5 7 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x1120ab 5 7 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x1120ab + BitVec.ofNat 64 5))

theorem row1120b0 : ScalarRow table 0x1120b0 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x1120b0 7) := by
  safe_negR64_plain0_none_none (negR64Effect 0x1120b0 7)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
