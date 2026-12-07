-- Generated from the linked coordinate Montgomery multiplier.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row10921a : ScalarRow table 0x10921a (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10921a 13 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10921a 13 0x0))

theorem row10921e : ScalarRow table 0x10921e (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10921e 0 12) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10921e 0 12)

theorem row109221 : ScalarRow table 0x109221 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x58)) (0x109221 + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x109221 5 (.sib 4 none 0 (.d8 0x58))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x109221 5 (.sib 4 none 0 (.d8 0x58))) (.operand (.sib 4 none 0 (.d8 0x58)) (0x109221 + BitVec.ofNat 64 5))

theorem row109226 : ScalarRow table 0x109226 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109226 8 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109226 8 2)

theorem row109229 : ScalarRow table 0x109229 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109229 11 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109229 11 0)

theorem row10922c : ScalarRow table 0x10922c (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x10922c 0 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x10922c 0 9)

theorem row10922f : ScalarRow table 0x10922f (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x28)) (0x10922f + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x10922f 5 (.sib 4 none 0 (.d8 0x28))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x10922f 5 (.sib 4 none 0 (.d8 0x28))) (.operand (.sib 4 none 0 (.d8 0x28)) (0x10922f + BitVec.ofNat 64 5))

theorem row109234 : ScalarRow table 0x109234 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109234 12 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109234 12 0)

theorem row109237 : ScalarRow table 0x109237 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109237 6 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109237 6 2)

theorem row10923a : ScalarRow table 0x10923a (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x38)) (0x10923a + BitVec.ofNat 64 5)) 8) .none .carry (addR64M64Effect 0x10923a 3 (.sib 4 none 0 (.d8 0x38))) := by
  safe_addR64M64_read8_none_carry (addR64M64Effect 0x10923a 3 (.sib 4 none 0 (.d8 0x38))) (.operand (.sib 4 none 0 (.d8 0x38)) (0x10923a + BitVec.ofNat 64 5))

theorem row10923f : ScalarRow table 0x10923f (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x10923f 12 10)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x10923f 12 10))

theorem row109242 : ScalarRow table 0x109242 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109242 6 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109242 6 0x0))

theorem row109246 : ScalarRow table 0x109246 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109246 12 13) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109246 12 13)

theorem row109249 : ScalarRow table 0x109249 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109249 6 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109249 6 0x0))

theorem row10924d : ScalarRow table 0x10924d (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x10924d 3 5) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x10924d 3 5)

theorem row109250 : ScalarRow table 0x109250 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109250 12 0x0)) := by
  safe_adcR64Imm8_plain0_carry_carry (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109250 12 0x0))

theorem row109254 : ScalarRow table 0x109254 (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109254 6 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x109254 6 0x0))

theorem row109258 : ScalarRow table 0x109258 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109258 0 9) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109258 0 9)

theorem row10925b : ScalarRow table 0x10925b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x40)) (0x10925b + BitVec.ofNat 64 5)) 8) .none .none (mulM64Effect 0x10925b 5 (.sib 4 none 0 (.d8 0x40))) := by
  safe_mulM64_read8_none_none (mulM64Effect 0x10925b 5 (.sib 4 none 0 (.d8 0x40))) (.operand (.sib 4 none 0 (.d8 0x40)) (0x10925b + BitVec.ofNat 64 5))

theorem row109260 : ScalarRow table 0x109260 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109260 10 0) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109260 10 0)

theorem row109263 : ScalarRow table 0x109263 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x109263 9 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x109263 9 2)

theorem row109266 : ScalarRow table 0x109266 (Window.mk .plain .stack 0) .none .carry (addR64R64Effect 0x109266 11 14) := by
  safe_addR64R64_plain0_none_carry (addR64R64Effect 0x109266 11 14)

theorem row109269 : ScalarRow table 0x109269 (Window.mk .plain .stack 0) .carry .carry (atFlags StatusFlags.CF (adcR64R64Effect 0x109269 10 8)) := by
  safe_adcR64R64_plain0_carry_carry (atFlags StatusFlags.CF (adcR64R64Effect 0x109269 10 8))

theorem row10926c : ScalarRow table 0x10926c (Window.mk .plain .stack 0) .carry .none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10926c 9 0x0)) := by
  safe_adcR64Imm8_plain0_carry_none (atFlags StatusFlags.CF (adcR64Imm8Effect 0x10926c 9 0x0))


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
