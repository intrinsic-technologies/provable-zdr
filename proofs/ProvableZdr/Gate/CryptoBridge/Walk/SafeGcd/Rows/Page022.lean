-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
theorem row11197f : ScalarRow table 0x11197f (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x11197f 3 15) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x11197f 3 15)

theorem row111982 : ScalarRow table 0x111982 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111982 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111982 2 1 5)

theorem row111984 : ScalarRow table 0x111984 (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x111984 3 3) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x111984 3 3)

theorem row111987 : ScalarRow table 0x111987 (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x111987 2 1 0) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x111987 2 1 0)

theorem row111989 : ScalarRow table 0x111989 (Window.mk .plain .stack 0) .none .none (shlR64ClEffect 0x111989 3 15) := by
  safe_shlR64Cl_plain0_none_none (shlR64ClEffect 0x111989 3 15)

theorem row11198c : ScalarRow table 0x11198c (Window.mk .plain .stack 0) .none .none (movR32R32Effect 0x11198c 2 1 5) := by
  safe_movR32R32_plain0_none_none (movR32R32Effect 0x11198c 2 1 5)

theorem row11198e : ScalarRow table 0x11198e (Window.mk .plain .stack 0) .none .none (shrR64ClEffect 0x11198e 3 2) := by
  safe_shrR64Cl_plain0_none_none (shrR64ClEffect 0x11198e 3 2)

theorem row111991 : ScalarRow table 0x111991 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111991 3 14) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111991 3 14)

theorem row111994 : ScalarRow table 0x111994 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x111994 2 15) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x111994 2 15)

theorem row111997 : ScalarRow table 0x111997 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x111997 0 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x111997 0 2)

theorem row11199a : ScalarRow table 0x11199a (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x50)) (0x11199a + BitVec.ofNat 64 5)) 8) .none .none (movR64M64Effect 0x11199a 7 (.sib 4 none 0 (.d8 0x50))) := by
  safe_movR64M64_read8_none_none (movR64M64Effect 0x11199a 7 (.sib 4 none 0 (.d8 0x50))) (.operand (.sib 4 none 0 (.d8 0x50)) (0x11199a + BitVec.ofNat 64 5))

theorem row11199f : ScalarRow table 0x11199f (Window.mk .plain .stack 0) .none .none (subR64R64Effect 0x11199f 0 7) := by
  safe_subR64R64_plain0_none_none (subR64R64Effect 0x11199f 0 7)

theorem row1119a2 : ScalarRow table 0x1119a2 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1119a2 1 2) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1119a2 1 2)

theorem row1119a5 : ScalarRow table 0x1119a5 (Window.mk .plain .stack 0) .none .none (notR64Effect 0x1119a5 1) := by
  safe_notR64_plain0_none_none (notR64Effect 0x1119a5 1)

theorem row1119a8 : ScalarRow table 0x1119a8 (Window.mk .plain .stack 0) .none .none (movR64R64Effect 0x1119a8 6 7) := by
  safe_movR64R64_plain0_none_none (movR64R64Effect 0x1119a8 6 7)

theorem row1119ab : ScalarRow table 0x1119ab (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1119ab 6 1) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1119ab 6 1)

theorem row1119ae : ScalarRow table 0x1119ae (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1119ae 1 7) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1119ae 1 7)

theorem row1119b1 : ScalarRow table 0x1119b1 (Window.mk .plain .stack 0) .none .none (andR64R64Effect 0x1119b1 1 0) := by
  safe_andR64R64_plain0_none_none (andR64R64Effect 0x1119b1 1 0)

theorem row1119b4 : ScalarRow table 0x1119b4 (Window.mk .plain .stack 0) .none .none (orR64R64Effect 0x1119b4 1 6) := by
  safe_orR64R64_plain0_none_none (orR64R64Effect 0x1119b4 1 6)

theorem row1119b7 : ScalarRow table 0x1119b7 (Window.mk .plain .stack 0) .none .none (shrR64Effect 0x1119b7 4 1 63) := by
  safe_shrR64_plain0_none_none (shrR64Effect 0x1119b7 4 1 63)

theorem row1119bb : ScalarRow table 0x1119bb (Window.mk .write (.operand (.sib 4 none 0 (.d8 0x10)) (0x1119bb + BitVec.ofNat 64 5)) 8) .none .none (movM64R64Effect 0x1119bb 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_movM64R64_write8_none_none (movM64R64Effect 0x1119bb 1 (.sib 4 none 0 (.d8 0x10)))

theorem row1119c0 : ScalarRow table 0x1119c0 (Window.mk .plain .stack 0) .none .none (leaR64Effect 0x1119c0 1 (.sib 4 none 0 (.d8 0x10))) := by
  safe_leaR64_plain0_none_none (leaR64Effect 0x1119c0 1 (.sib 4 none 0 (.d8 0x10)))

theorem row1119c5 : ScalarRow table 0x1119c5 (Window.mk .plain .stack 0) .none .none (xorR32R32Effect 0x1119c5 3 9 9) := by
  safe_xorR32R32_plain0_none_none (xorR32R32Effect 0x1119c5 3 9 9)

theorem row1119c8 : ScalarRow table 0x1119c8 (Window.mk .read (.operand (.sib 4 none 0 (.d8 0x10)) (0x1119c8 + BitVec.ofNat 64 5)) 8) .none .none (subR64M64Effect 0x1119c8 9 (.sib 4 none 0 (.d8 0x10))) := by
  safe_subR64M64_read8_none_none (subR64M64Effect 0x1119c8 9 (.sib 4 none 0 (.d8 0x10))) (.operand (.sib 4 none 0 (.d8 0x10)) (0x1119c8 + BitVec.ofNat 64 5))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
