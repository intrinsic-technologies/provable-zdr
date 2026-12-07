-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row111a71 : ScalarRow table 0x111a71 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111a71 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111a71 2 1 5)

theorem row111a73 : ScalarRow table 0x111a73 (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x111a73 3 13) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x111a73 3 13)

theorem row111a76 : ScalarRow table 0x111a76 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a76 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x111a76 8 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x111a76 8 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a76 + BitVec.ofNat 64 5))

theorem row111a7b : ScalarRow table 0x111a7b (Window.mk .read (.operand (.sib 4 none 0 (.d8 0xf)) (0x111a7b + BitVec.ofNat 64 5)) 1) .none .none (movzxR32M8Effect 0x111a7b 5 5 (.sib 4 none 0 (.d8 0xf))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111a7b 5 5 (.sib 4 none 0 (.d8 0xf))) (.operand (.sib 4 none 0 (.d8 0xf)) (0x111a7b + BitVec.ofNat 64 5))

theorem row111a80 : ScalarRow table 0x111a80 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0xe)) (0x111a80 + BitVec.ofNat 64 5)) 1) .none .none (xorR8M8Effect 0x111a80 5 5 (.sib 4 none 0 (.d8 0xe))) := by
  safe_xorR8M8_read1_none_none (xorR8M8Effect 0x111a80 5 5 (.sib 4 none 0 (.d8 0xe))) (.operand (.sib 4 none 0 (.d8 0xe)) (0x111a80 + BitVec.ofNat 64 5))

theorem row111a85 : ScalarRow table 0x111a85 (Window.mk .plain .stack 0) .none .zero (testR64R64Effect 0x111a85 13 13) := by
  safe_testR64R64_plain0_none_zero (testR64R64Effect 0x111a85 13 13)

theorem row111a88 : ScalarRow table 0x111a88 (Window.mk .plain .stack 0) .zero .none (atFlags (condHolds 4) (setccR8Effect 0x111a88 3 1)) := by
  safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x111a88 3 1))

theorem row111a8b : ScalarRow table 0x111a8b (Window.mk .plain .stack 0) .none .none (andR8R8Effect 0x111a8b 3 1 8) := by
  safe_andR8R8_plain0_none_none (andR8R8Effect 0x111a8b 3 1 8)

theorem row111a8e : ScalarRow table 0x111a8e (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a8e + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111a8e 4 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111a8e 4 1 (.sib 4 none 0 (.d8 0x10)))

theorem row111a92 : ScalarRow table 0x111a92 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111a92 10 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111a92 10 (.sib 4 none 0 (.d8 0x10)))

theorem row111a97 : ScalarRow table 0x111a97 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a97 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x111a97 6 10 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111a97 6 10 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111a97 + BitVec.ofNat 64 6))

theorem row111a9d : ScalarRow table 0x111a9d (Window.mk .plain .stack 0) .none .none (decR64Effect 0x111a9d 10) := by
  safe_decR64_plain0_none_none (decR64Effect 0x111a9d 10)

theorem row111aa0 : ScalarRow table 0x111aa0 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111aa0 10 8) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111aa0 10 8)

theorem row111aa3 : ScalarRow table 0x111aa3 (Window.mk .plain .stack 0) .none .none (sarR64Effect 0x111aa3 4 10 63) := by
  safe_sarR64_plain0_none_none (sarR64Effect 0x111aa3 4 10 63)

theorem row111aa7 : ScalarRow table 0x111aa7 (Window.mk .plain .stack 0) .none .none (addR64R64Effect 0x111aa7 10 13) := by
  safe_addR64R64_plain0_none_none (addR64R64Effect 0x111aa7 10 13)

theorem row111aaa : ScalarRow table 0x111aaa (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x111aaa 4 10 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x111aaa 4 10 63)

theorem row111aae : ScalarRow table 0x111aae (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111aae + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x111aae 10 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x111aae 10 (.sib 4 none 0 (.d8 0x10)))

theorem row111ab3 : ScalarRow table 0x111ab3 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111ab3 8 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111ab3 8 (.sib 4 none 0 (.d8 0x10)))

theorem row111ab8 : ScalarRow table 0x111ab8 (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x111ab8 + BitVec.ofNat 64 4)) 1) .none .none (movM8R8Effect 0x111ab8 4 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM8R8_write1_none_none (movM8R8Effect 0x111ab8 4 1 (.sib 4 none 0 (.d8 0x10)))

theorem row111abc : ScalarRow table 0x111abc (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x111abc 10 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x111abc 10 (.sib 4 none 0 (.d8 0x10)))

theorem row111ac1 : ScalarRow table 0x111ac1 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x111ac1 + BitVec.ofNat 64 6)) 1) .none .none (movzxR32M8Effect 0x111ac1 6 8 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movzxR32M8_read1_none_none (movzxR32M8Effect 0x111ac1 6 8 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x111ac1 + BitVec.ofNat 64 6))

theorem row111ac7 : ScalarRow table 0x111ac7 (Window.mk .plain .stack 0) .none .none (xorR64R64Effect 0x111ac7 2 0) := by
  safe_xorR64R64_plain0_none_none (xorR64R64Effect 0x111ac7 2 0)

theorem row111aca : ScalarRow table 0x111aca (Window.mk .plain .stack 0) .none .none (negR64Effect 0x111aca 8) := by
  safe_negR64_plain0_none_none (negR64Effect 0x111aca 8)

theorem row111acd : ScalarRow table 0x111acd (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x111acd 8 2) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x111acd 8 2)


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
