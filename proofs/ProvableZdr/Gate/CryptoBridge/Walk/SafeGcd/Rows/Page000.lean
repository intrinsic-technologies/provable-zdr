-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111220 : ScalarRow table 0x111220 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111220 1 5) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111220 1 5)

theorem row111221 : ScalarRow table 0x111221 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111221 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111221 2 15)

theorem row111223 : ScalarRow table 0x111223 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111223 2 14) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111223 2 14)

theorem row111225 : ScalarRow table 0x111225 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111225 2 13) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111225 2 13)

theorem row111227 : ScalarRow table 0x111227 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111227 2 12) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111227 2 12)

theorem row111229 : ScalarRow table 0x111229 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111229 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111229 1 3)

theorem row11122a : ScalarRow table 0x11122a (Window.mk .plain .stack 0) .none .none (subR64Imm8Effect 0x11122a 4 0x40) := by
  safe_subR64Imm8_plain0_none_none (subR64Imm8Effect 0x11122a 4 0x40)

theorem row11122e : ScalarRow table 0x11122e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11122e 11 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11122e 11 2)

theorem row111231 : ScalarRow table 0x111231 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111231 2 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111231 2 1)

theorem row111234 : ScalarRow table 0x111234 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111234 4 2 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111234 4 2 63)

theorem row111238 : ScalarRow table 0x111238 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x20)) (0x111238 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111238 2 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111238 2 (.sib 4 none 0 (.d8 0x20)))

theorem row11123d : ScalarRow table 0x11123d (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11123d 0 1) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11123d 0 1)

theorem row111240 : ScalarRow table 0x111240 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111240 0) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111240 0)

theorem row111243 : ScalarRow table 0x111243 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111243 + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x111243 3 2 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111243 3 2 (.sib 4 none 0 .none))

theorem row111246 : ScalarRow table 0x111246 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111246 2 4) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111246 2 4)

theorem row111249 : ScalarRow table 0x111249 (Window.mk .read (.operand (.sib 4 none 0 .none) (0x111249 + BitVec.ofNat 64 4)) 1) .none .none (movzxR32M8Effect 0x111249 4 3 (.sib 4 none 0 .none)) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111249 4 3 (.sib 4 none 0 .none)) (.operand (.sib 4 none 0 .none) (0x111249 + BitVec.ofNat 64 4))

theorem row11124d : ScalarRow table 0x11124d (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x11124d 0 1) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x11124d 0 1)

theorem row111250 : ScalarRow table 0x111250 (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111250 3) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111250 3)

theorem row111253 : ScalarRow table 0x111253 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111253 3 0) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111253 3 0)

theorem row111256 : ScalarRow table 0x111256 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111256 3 1) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111256 3 1)

theorem row111259 : ScalarRow table 0x111259 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111259 0 8) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111259 0 8)

theorem row11125c : ScalarRow table 0x11125c (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x11125c 4 0 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x11125c 4 0 63)

theorem row111260 : ScalarRow table 0x111260 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x18)) (0x111260 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111260 0 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111260 0 (.sib 4 none 0 (.d8 0x18)))

theorem row111265 : ScalarRow table 0x111265 (Window.mk .write (.operand (.sib 4 none 0 .none) (0x111265 + BitVec.ofNat 64 3)) 1) .none .none (movM8R8Effect 0x111265 3 0 (.sib 4 none 0 .none)) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111265 3 0 (.sib 4 none 0 .none))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
