-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111cd8 : ScalarRow table 0x111cd8 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x148)) (0x111cd8 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111cd8 0 (.sib 4 none 0 (.d32 0x148))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111cd8 0 (.sib 4 none 0 (.d32 0x148)))

theorem row111ce0 : ScalarRow table 0x111ce0 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111ce0 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111ce0 4 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111ce0 4 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111ce4 : ScalarRow table 0x111ce4 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111ce4 1 (.sib 4 none 0 (.d8 0x3))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111ce4 1 (.sib 4 none 0 (.d8 0x3)))

theorem row111ce9 : ScalarRow table 0x111ce9 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111ce9 0 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111ce9 0 3)

theorem row111cec : ScalarRow table 0x111cec (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111cec 4 0 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111cec 4 0 63)

theorem row111cf0 : ScalarRow table 0x111cf0 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x138)) (0x111cf0 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111cf0 0 (.sib 4 none 0 (.d32 0x138))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111cf0 0 (.sib 4 none 0 (.d32 0x138)))

theorem row111cf8 : ScalarRow table 0x111cf8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111cf8 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111cf8 4 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111cf8 4 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111cfc : ScalarRow table 0x111cfc (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111cfc 7 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111cfc 7 13)

theorem row111cff : ScalarRow table 0x111cff (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111cff 6 (.sib 4 none 0 (.d8 0x58))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111cff 6 (.sib 4 none 0 (.d8 0x58)))

theorem row111d04 : ScalarRow table 0x111d04 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111d04 2 (.sib 4 none 0 (.d32 0x88))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111d04 2 (.sib 4 none 0 (.d32 0x88)))

theorem row111d0c : ScalarRow table 0x111d0c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111d0c 1 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111d0c 1 15)

theorem row111d0f : ScalarRow table 0x111d0f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111d0f 8 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111d0f 8 3)

theorem row111d12 : ScalarRow table 0x111d12 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x4)) (0x111d12 + BitVec.ofNat 64 5)) 4) .none .none (movR32M32Effect 0x111d12 9 (.sib 4 none 0 (.d8 0x4))) := by
  safe_movR32M32_read4_none_none (movR32M32Effect 0x111d12 9 (.sib 4 none 0 (.d8 0x4))) (.operand (.sib 4 none 0 (.d8 0x4)) (0x111d12 + BitVec.ofNat 64 5))

theorem row111d17 : ScalarRow table 0x111d17 (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x1115d0) 0x111d1c) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x1115d0) 0x111d1c)

theorem row111d1c : ScalarRow table 0x111d1c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111d1c 0 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111d1c 0 14)

theorem row111d1f : ScalarRow table 0x111d1f (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111d1f 4 0 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111d1f 4 0 63)

theorem row111d23 : ScalarRow table 0x111d23 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x140)) (0x111d23 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111d23 0 (.sib 4 none 0 (.d32 0x140))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111d23 0 (.sib 4 none 0 (.d32 0x140)))

theorem row111d2b : ScalarRow table 0x111d2b (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111d2b + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111d2b 4 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111d2b 4 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111d2f : ScalarRow table 0x111d2f (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111d2f 1 (.sib 4 none 0 (.d8 0x3))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111d2f 1 (.sib 4 none 0 (.d8 0x3)))

theorem row111d34 : ScalarRow table 0x111d34 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111d34 0 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111d34 0 12)

theorem row111d37 : ScalarRow table 0x111d37 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111d37 4 0 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111d37 4 0 63)

theorem row111d3b : ScalarRow table 0x111d3b (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x130)) (0x111d3b + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111d3b 0 (.sib 4 none 0 (.d32 0x130))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111d3b 0 (.sib 4 none 0 (.d32 0x130)))

theorem row111d43 : ScalarRow table 0x111d43 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111d43 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111d43 4 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111d43 4 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111d47 : ScalarRow table 0x111d47 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111d47 7 (.sib 4 none 0 (.d8 0x30))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111d47 7 (.sib 4 none 0 (.d8 0x30)))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
