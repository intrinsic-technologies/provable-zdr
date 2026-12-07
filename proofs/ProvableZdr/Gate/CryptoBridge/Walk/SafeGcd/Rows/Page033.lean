-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111e4b : ScalarRow table 0x111e4b (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x3)) (0x111e4b + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111e4b 4 0 (.sib 4 none 0 (.d8 0x3))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111e4b 4 0 (.sib 4 none 0 (.d8 0x3)))

theorem row111e4f : ScalarRow table 0x111e4f (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111e4f 7 (.sib 4 none 0 (.d8 0x30))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111e4f 7 (.sib 4 none 0 (.d8 0x30)))

theorem row111e54 : ScalarRow table 0x111e54 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111e54 6 (.sib 4 none 0 (.d32 0xb0))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111e54 6 (.sib 4 none 0 (.d32 0xb0)))

theorem row111e5c : ScalarRow table 0x111e5c (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111e5c 2 (.sib 4 none 0 (.d32 0xd8))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111e5c 2 (.sib 4 none 0 (.d32 0xd8)))

theorem row111e64 : ScalarRow table 0x111e64 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111e64 1 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111e64 1 14)

theorem row111e67 : ScalarRow table 0x111e67 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111e67 8 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111e67 8 12)

theorem row111e6a : ScalarRow table 0x111e6a (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x4)) (0x111e6a + BitVec.ofNat 64 5)) 4) .none .none (movR32M32Effect 0x111e6a 14 (.sib 4 none 0 (.d8 0x4))) := by
  safe_movR32M32_read4_none_none (movR32M32Effect 0x111e6a 14 (.sib 4 none 0 (.d8 0x4))) (.operand (.sib 4 none 0 (.d8 0x4)) (0x111e6a + BitVec.ofNat 64 5))

theorem row111e6f : ScalarRow table 0x111e6f (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111e6f 3 9 14) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111e6f 3 9 14)

theorem row111e72 : ScalarRow table 0x111e72 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111e72 2 15) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111e72 2 15)

theorem row111e74 : ScalarRow table 0x111e74 (Window.mk .write .push 8) .none .none (pushR64Effect 0x111e74 1 3) := by
  safe_pushR64_write8_none_none (pushR64Effect 0x111e74 1 3)

theorem row111e75 : ScalarRow table 0x111e75 (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x1116c0) 0x111e7a) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x1116c0) 0x111e7a)

theorem row111e7a : ScalarRow table 0x111e7a (Window.mk .plain .stack 0) .none .none (addR64Imm8Effect 0x111e7a 4 0x10) := by
  safe_addR64Imm8_plain0_none_none (addR64Imm8Effect 0x111e7a 4 0x10)

theorem row111e7e : ScalarRow table 0x111e7e (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x111e7e + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111e7e 0 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111e7e 0 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x111e7e + BitVec.ofNat 64 5))

theorem row111e83 : ScalarRow table 0x111e83 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xd0)) (0x111e83 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111e83 0 (.sib 4 none 0 (.d32 0xd0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111e83 0 (.sib 4 none 0 (.d32 0xd0)))

theorem row111e8b : ScalarRow table 0x111e8b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x111e8b + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111e8b 0 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111e8b 0 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x111e8b + BitVec.ofNat 64 5))

theorem row111e90 : ScalarRow table 0x111e90 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xc8)) (0x111e90 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111e90 0 (.sib 4 none 0 (.d32 0xc8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111e90 0 (.sib 4 none 0 (.d32 0xc8)))

theorem row111e98 : ScalarRow table 0x111e98 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x111e98 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111e98 0 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111e98 0 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x111e98 + BitVec.ofNat 64 5))

theorem row111e9d : ScalarRow table 0x111e9d (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xc0)) (0x111e9d + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111e9d 0 (.sib 4 none 0 (.d32 0xc0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111e9d 0 (.sib 4 none 0 (.d32 0xc0)))

theorem row111ea5 : ScalarRow table 0x111ea5 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111ea5 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111ea5 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111ea5 0 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111ea5 + BitVec.ofNat 64 5))

theorem row111eaa : ScalarRow table 0x111eaa (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111eaa + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111eaa 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111eaa 1 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111eaa + BitVec.ofNat 64 5))

theorem row111eaf : ScalarRow table 0x111eaf (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xb8)) (0x111eaf + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111eaf 1 (.sib 4 none 0 (.d32 0xb8))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111eaf 1 (.sib 4 none 0 (.d32 0xb8)))

theorem row111eb7 : ScalarRow table 0x111eb7 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0xb0)) (0x111eb7 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111eb7 0 (.sib 4 none 0 (.d32 0xb0))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111eb7 0 (.sib 4 none 0 (.d32 0xb0)))

theorem row111ebf : ScalarRow table 0x111ebf (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111ebf 2 (.sib 4 none 0 (.d8 0x30))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111ebf 2 (.sib 4 none 0 (.d8 0x30)))

theorem row111ec4 : ScalarRow table 0x111ec4 (Window.mk .read (.operand (.base 2 .none) (0x111ec4 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x111ec4 0 (.base 2 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111ec4 0 (.base 2 .none)) (.operand (.base 2 .none) (0x111ec4 + BitVec.ofNat 64 3))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
