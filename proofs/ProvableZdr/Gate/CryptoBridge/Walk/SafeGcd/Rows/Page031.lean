-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111d4c : ScalarRow table 0x111d4c (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111d4c 6 (.sib 4 none 0 (.d8 0x58))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111d4c 6 (.sib 4 none 0 (.d8 0x58)))

theorem row111d51 : ScalarRow table 0x111d51 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111d51 2 (.sib 4 none 0 (.d32 0x88))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111d51 2 (.sib 4 none 0 (.d32 0x88)))

theorem row111d59 : ScalarRow table 0x111d59 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111d59 1 14) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111d59 1 14)

theorem row111d5c : ScalarRow table 0x111d5c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111d5c 8 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111d5c 8 12)

theorem row111d5f : ScalarRow table 0x111d5f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x4)) (0x111d5f + BitVec.ofNat 64 5)) 4) .none .none (movR32M32Effect 0x111d5f 9 (.sib 4 none 0 (.d8 0x4))) := by
  safe_movR32M32_read4_none_none (movR32M32Effect 0x111d5f 9 (.sib 4 none 0 (.d8 0x4))) (.operand (.sib 4 none 0 (.d8 0x4)) (0x111d5f + BitVec.ofNat 64 5))

theorem row111d64 : ScalarRow table 0x111d64 (Window.mk .write .push 8) .none .none (callEffect (fun _ => 0x1115d0) 0x111d69) := by
  safe_call_write8_none_none (callEffect (fun _ => 0x1115d0) 0x111d69)

theorem row111d69 : ScalarRow table 0x111d69 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x111d69 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111d69 0 (.sib 4 none 0 (.d8 0x28))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111d69 0 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x111d69 + BitVec.ofNat 64 5))

theorem row111d6e : ScalarRow table 0x111d6e (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x78)) (0x111d6e + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111d6e 0 (.sib 4 none 0 (.d8 0x78))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111d6e 0 (.sib 4 none 0 (.d8 0x78)))

theorem row111d73 : ScalarRow table 0x111d73 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x20)) (0x111d73 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111d73 0 (.sib 4 none 0 (.d8 0x20))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111d73 0 (.sib 4 none 0 (.d8 0x20))) (.operand (.sib 4 none 0 (.d8 0x20)) (0x111d73 + BitVec.ofNat 64 5))

theorem row111d78 : ScalarRow table 0x111d78 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x70)) (0x111d78 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111d78 0 (.sib 4 none 0 (.d8 0x70))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111d78 0 (.sib 4 none 0 (.d8 0x70)))

theorem row111d7d : ScalarRow table 0x111d7d (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x18)) (0x111d7d + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111d7d 0 (.sib 4 none 0 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111d7d 0 (.sib 4 none 0 (.d8 0x18))) (.operand (.sib 4 none 0 (.d8 0x18)) (0x111d7d + BitVec.ofNat 64 5))

theorem row111d82 : ScalarRow table 0x111d82 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x68)) (0x111d82 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111d82 0 (.sib 4 none 0 (.d8 0x68))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111d82 0 (.sib 4 none 0 (.d8 0x68)))

theorem row111d87 : ScalarRow table 0x111d87 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x8)) (0x111d87 + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111d87 0 (.sib 4 none 0 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111d87 0 (.sib 4 none 0 (.d8 0x8))) (.operand (.sib 4 none 0 (.d8 0x8)) (0x111d87 + BitVec.ofNat 64 5))

theorem row111d8c : ScalarRow table 0x111d8c (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111d8c + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x111d8c 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111d8c 1 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111d8c + BitVec.ofNat 64 5))

theorem row111d91 : ScalarRow table 0x111d91 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x60)) (0x111d91 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111d91 1 (.sib 4 none 0 (.d8 0x60))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111d91 1 (.sib 4 none 0 (.d8 0x60)))

theorem row111d96 : ScalarRow table 0x111d96 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x58)) (0x111d96 + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111d96 0 (.sib 4 none 0 (.d8 0x58))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111d96 0 (.sib 4 none 0 (.d8 0x58)))

theorem row111d9b : ScalarRow table 0x111d9b (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111d9b 2 (.sib 4 none 0 (.d8 0x30))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111d9b 2 (.sib 4 none 0 (.d8 0x30)))

theorem row111da0 : ScalarRow table 0x111da0 (Window.mk .read (.operand (.base 2 .none) (0x111da0 + BitVec.ofNat 64 3)) 8) .none .none (movR64M64Effect 0x111da0 0 (.base 2 .none)) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111da0 0 (.base 2 .none)) (.operand (.base 2 .none) (0x111da0 + BitVec.ofNat 64 3))

theorem row111da3 : ScalarRow table 0x111da3 (Window.mk .read (.operand (.base 2 (.d8 0x8)) (0x111da3 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111da3 1 (.base 2 (.d8 0x8))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111da3 1 (.base 2 (.d8 0x8))) (.operand (.base 2 (.d8 0x8)) (0x111da3 + BitVec.ofNat 64 4))

theorem row111da7 : ScalarRow table 0x111da7 (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x88)) (0x111da7 + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111da7 0 (.sib 4 none 0 (.d32 0x88))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111da7 0 (.sib 4 none 0 (.d32 0x88)))

theorem row111daf : ScalarRow table 0x111daf (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x90)) (0x111daf + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111daf 1 (.sib 4 none 0 (.d32 0x90))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111daf 1 (.sib 4 none 0 (.d32 0x90)))

theorem row111db7 : ScalarRow table 0x111db7 (Window.mk .read (.operand (.base 2 (.d8 0x10)) (0x111db7 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111db7 0 (.base 2 (.d8 0x10))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111db7 0 (.base 2 (.d8 0x10))) (.operand (.base 2 (.d8 0x10)) (0x111db7 + BitVec.ofNat 64 4))

theorem row111dbb : ScalarRow table 0x111dbb (Window.mk .write (.operand (.sib 4 none 0 (.d32 0x98)) (0x111dbb + BitVec.ofNat 64 8)) 8) .none .none (movM64R64Effect 0x111dbb 0 (.sib 4 none 0 (.d32 0x98))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111dbb 0 (.sib 4 none 0 (.d32 0x98)))

theorem row111dc3 : ScalarRow table 0x111dc3 (Window.mk .read (.operand (.base 2 (.d8 0x18)) (0x111dc3 + BitVec.ofNat 64 4)) 8) .none .none (movR64M64Effect 0x111dc3 0 (.base 2 (.d8 0x18))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x111dc3 0 (.base 2 (.d8 0x18))) (.operand (.base 2 (.d8 0x18)) (0x111dc3 + BitVec.ofNat 64 4))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
