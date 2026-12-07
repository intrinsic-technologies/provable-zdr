-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111dc7 : ScalarRow table 0x111dc7 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xa0)) (0x111dc7 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111dc7 0 (.sib 4 none 0 (.d32 0xa0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111dc7 0 (.sib 4 none 0 (.d32 0xa0)))

theorem row111dcf : ScalarRow table 0x111dcf (Window.mk .read (.operand (.base 2 (.d8 0x20)) (0x111dcf + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111dcf 0 (.base 2 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111dcf 0 (.base 2 (.d8 0x20))) (.operand (.base 2 (.d8 0x20)) (0x111dcf + BitVec.ofNat 64 4))

theorem row111dd3 : ScalarRow table 0x111dd3 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xa8)) (0x111dd3 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111dd3 0 (.sib 4 none 0 (.d32 0xa8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111dd3 0 (.sib 4 none 0 (.d32 0xa8)))

theorem row111ddb : ScalarRow table 0x111ddb (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x148)) (0x111ddb + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111ddb 0 (.sib 4 none 0 (.d32 0x148))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111ddb 0 (.sib 4 none 0 (.d32 0x148))) (.operand (.sib 4 none 0 (.d32 0x148)) (0x111ddb + BitVec.ofNat 64 8))

theorem row111de3 : ScalarRow table 0x111de3 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111de3 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111de3 4 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111de3 4 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111de7 : ScalarRow table 0x111de7 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111de7 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111de7 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111dec : ScalarRow table 0x111dec (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x138)) (0x111dec + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111dec 1 (.sib 4 none 0 (.d32 0x138))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111dec 1 (.sib 4 none 0 (.d32 0x138))) (.operand (.sib 4 none 0 (.d32 0x138)) (0x111dec + BitVec.ofNat 64 8))

theorem row111df4 : ScalarRow table 0x111df4 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111df4 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111df4 4 1 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111df4 4 1 (.sib 4 none 0 (.d8 0x3)))

theorem row111df8 : ScalarRow table 0x111df8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111df8 7 13) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111df8 7 13)

theorem row111dfb : ScalarRow table 0x111dfb (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111dfb 6 (.sib 4 none 0 (.d32 0xb0))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111dfb 6 (.sib 4 none 0 (.d32 0xb0)))

theorem row111e03 : ScalarRow table 0x111e03 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111e03 2 (.sib 4 none 0 (.d32 0xd8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111e03 2 (.sib 4 none 0 (.d32 0xd8)))

theorem row111e0b : ScalarRow table 0x111e0b (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111e0b 1 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111e0b 1 15)

theorem row111e0e : ScalarRow table 0x111e0e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111e0e 8 3) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111e0e 8 3)

theorem row111e11 : ScalarRow table 0x111e11 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x4)) (0x111e11 + BitVec.ofNat 64 5)) 4) .none .none (movR32M32Effect 0x111e11 9 (.sib 4 none 0 (.d8 0x4))) := by
  safe_movR32M32_read4_none_none (movR32M32Effect 0x111e11 9 (.sib 4 none 0 (.d8 0x4))) (.operand (.sib 4 none 0 (.d8 0x4)) (0x111e11 + BitVec.ofNat 64 5))

theorem row111e16 : ScalarRow table 0x111e16 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x128)) (0x111e16 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111e16 15 (.sib 4 none 0 (.d32 0x128))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111e16 15 (.sib 4 none 0 (.d32 0x128))) (.operand (.sib 4 none 0 (.d32 0x128)) (0x111e16 + BitVec.ofNat 64 8))

theorem row111e1e : ScalarRow table 0x111e1e (Window.mk .write .push 8) .none .none (pushR64Effect 0x111e1e 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111e1e 2 15)

theorem row111e20 : ScalarRow table 0x111e20 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x88)) (0x111e20 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111e20 3 (.sib 4 none 0 (.d32 0x88))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111e20 3 (.sib 4 none 0 (.d32 0x88))) (.operand (.sib 4 none 0 (.d32 0x88)) (0x111e20 + BitVec.ofNat 64 8))

theorem row111e28 : ScalarRow table 0x111e28 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111e28 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111e28 1 3)

theorem row111e29 : ScalarRow table 0x111e29 (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x1116c0) 0x111e2e) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x1116c0) 0x111e2e)

theorem row111e2e : ScalarRow table 0x111e2e (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x111e2e 4 0x10) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x111e2e 4 0x10)

theorem row111e32 : ScalarRow table 0x111e32 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x140)) (0x111e32 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111e32 0 (.sib 4 none 0 (.d32 0x140))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111e32 0 (.sib 4 none 0 (.d32 0x140))) (.operand (.sib 4 none 0 (.d32 0x140)) (0x111e32 + BitVec.ofNat 64 8))

theorem row111e3a : ScalarRow table 0x111e3a (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111e3a + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111e3a 4 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111e3a 4 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111e3e : ScalarRow table 0x111e3e (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111e3e 1 (.sib 4 none 0 (.d8 0x3))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111e3e 1 (.sib 4 none 0 (.d8 0x3)))

theorem row111e43 : ScalarRow table 0x111e43 (Window.mk .read (.operand (.sib 4 none 0 (.d32 0x130)) (0x111e43 + BitVec.ofNat 64 8)) 8) .none .none (movR64M64Effect 0x111e43 0 (.sib 4 none 0 (.d32 0x130))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111e43 0 (.sib 4 none 0 (.d32 0x130))) (.operand (.sib 4 none 0 (.d32 0x130)) (0x111e43 + BitVec.ofNat 64 8))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
