-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111268 : ScalarRow table 0x111268 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111268 0 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111268 0 4)

theorem row11126b : ScalarRow table 0x11126b (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11126b 0 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11126b 0 3)

theorem row11126e : ScalarRow table 0x11126e (Window.mk .read (.operand (.base 6 .none) (0x11126e + BitVec.ofNat 64 3)) 8) .none .none (mulM64Effect 0x11126e 3 (.base 6 .none)) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x11126e 3 (.base 6 .none)) (.operand (.base 6 .none) (0x11126e + BitVec.ofNat 64 3))

theorem row111271 : ScalarRow table 0x111271 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111271 10 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111271 10 0)

theorem row111274 : ScalarRow table 0x111274 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111274 14 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111274 14 2)

theorem row111277 : ScalarRow table 0x111277 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111277 1 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111277 1 8)

theorem row11127a : ScalarRow table 0x11127a (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11127a 1) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11127a 1)

theorem row11127d : ScalarRow table 0x11127d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11127d 0 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11127d 0 3)

theorem row111280 : ScalarRow table 0x111280 (Window.mk .read (.operand (.base 6 (.d8 0x8)) (0x111280 + BitVec.ofNat 64 4)) 8) .none .none (mulM64Effect 0x111280 4 (.base 6 (.d8 0x8))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x111280 4 (.base 6 (.d8 0x8))) (.operand (.base 6 (.d8 0x8)) (0x111280 + BitVec.ofNat 64 4))

theorem row111284 : ScalarRow table 0x111284 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111284 9 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111284 9 0)

theorem row111287 : ScalarRow table 0x111287 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111287 15 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111287 15 2)

theorem row11128a : ScalarRow table 0x11128a (Window.mk .read (.operand (.sib 4 none 0 .none) (0x11128a + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x11128a 5 13 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x11128a 5 13 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x11128a + BitVec.ofNat 64 5))

theorem row11128f : ScalarRow table 0x11128f (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11128f 1 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11128f 1 8)

theorem row111292 : ScalarRow table 0x111292 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111292 0 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111292 0 3)

theorem row111295 : ScalarRow table 0x111295 (Window.mk .read (.operand (.base 6 (.d8 0x10)) (0x111295 + BitVec.ofNat 64 4)) 8) .none .none (mulM64Effect 0x111295 4 (.base 6 (.d8 0x10))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x111295 4 (.base 6 (.d8 0x10))) (.operand (.base 6 (.d8 0x10)) (0x111295 + BitVec.ofNat 64 4))

theorem row111299 : ScalarRow table 0x111299 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111299 12 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111299 12 0)

theorem row11129c : ScalarRow table 0x11129c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11129c 5 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11129c 5 2)

theorem row11129f : ScalarRow table 0x11129f (Window.mk .plain .stack 0) .none .none (negR64Effect 0x11129f 13) := by
  safe_negR64_plain0_none_none (negR64Effect 0x11129f 13)

theorem row1112a2 : ScalarRow table 0x1112a2 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1112a2 13 1) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1112a2 13 1)

theorem row1112a5 : ScalarRow table 0x1112a5 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112a5 0 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112a5 0 3)

theorem row1112a8 : ScalarRow table 0x1112a8 (Window.mk .read (.operand (.base 6 (.d8 0x18)) (0x1112a8 + BitVec.ofNat 64 4)) 8) .none .none (mulM64Effect 0x1112a8 4 (.base 6 (.d8 0x18))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x1112a8 4 (.base 6 (.d8 0x18))) (.operand (.base 6 (.d8 0x18)) (0x1112a8 + BitVec.ofNat 64 4))

theorem row1112ac : ScalarRow table 0x1112ac (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112ac 3 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112ac 3 0)

theorem row1112af : ScalarRow table 0x1112af (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1112af 1 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1112af 1 2)

theorem row1112b2 : ScalarRow table 0x1112b2 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x1112b2 13 8) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x1112b2 13 8)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
