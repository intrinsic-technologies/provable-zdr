-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page006

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p11142f_111d1c_1115e6 : Checked Allowed p11142f_111d1c_1115e6 := by
  apply Checked.row row11142f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((xorR32R32Effect 0x11142f 3 9 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111432_111d1c_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11142f_111d69_1115e6 : Checked Allowed p11142f_111d69_1115e6 := by
  apply Checked.row row11142f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((xorR32R32Effect 0x11142f 3 9 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111432_111d69_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11142f_111e2e_1116de : Checked Allowed p11142f_111e2e_1116de := by
  apply Checked.row row11142f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((xorR32R32Effect 0x11142f 3 9 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111432_111e2e_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11142f_111e7a_1116de : Checked Allowed p11142f_111e7a_1116de := by
  apply Checked.row row11142f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((xorR32R32Effect 0x11142f 3 9 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111432_111e7a_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111432_111d1c_1115e6 : Checked Allowed p111432_111d1c_1115e6 := by
  apply Checked.row row111432
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111432 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((subR64M64Effect 0x111432 9 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111436_111d1c_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111432_111d69_1115e6 : Checked Allowed p111432_111d69_1115e6 := by
  apply Checked.row row111432
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111432 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((subR64M64Effect 0x111432 9 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111436_111d69_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111432_111e2e_1116de : Checked Allowed p111432_111e2e_1116de := by
  apply Checked.row row111432
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111432 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((subR64M64Effect 0x111432 9 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111436_111e2e_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111432_111e7a_1116de : Checked Allowed p111432_111e7a_1116de := by
  apply Checked.row row111432
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111432 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((subR64M64Effect 0x111432 9 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111436_111e7a_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111436_111d1c_1115e6 : Checked Allowed p111436_111d1c_1115e6 := by
  apply Checked.row row111436
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111436 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111439_111d1c_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111436_111d69_1115e6 : Checked Allowed p111436_111d69_1115e6 := by
  apply Checked.row row111436
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111436 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111439_111d69_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111436_111e2e_1116de : Checked Allowed p111436_111e2e_1116de := by
  apply Checked.row row111436
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111436 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111439_111e2e_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111436_111e7a_1116de : Checked Allowed p111436_111e7a_1116de := by
  apply Checked.row row111436
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111436 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111439_111e7a_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111439_111d1c_1115e6 : Checked Allowed p111439_111d1c_1115e6 := by
  apply Checked.row row111439
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((subR64R64Effect 0x111439 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11143c_111d1c_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111439_111d69_1115e6 : Checked Allowed p111439_111d69_1115e6 := by
  apply Checked.row row111439
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((subR64R64Effect 0x111439 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11143c_111d69_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111439_111e2e_1116de : Checked Allowed p111439_111e2e_1116de := by
  apply Checked.row row111439
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((subR64R64Effect 0x111439 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11143c_111e2e_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111439_111e7a_1116de : Checked Allowed p111439_111e7a_1116de := by
  apply Checked.row row111439
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((subR64R64Effect 0x111439 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11143c_111e7a_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11143c_111d1c_1115e6 : Checked Allowed p11143c_111d1c_1115e6 := by
  apply Checked.row row11143c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((sarR64Effect 0x11143c 4 9 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111440_111d1c_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11143c_111d69_1115e6 : Checked Allowed p11143c_111d69_1115e6 := by
  apply Checked.row row11143c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((sarR64Effect 0x11143c 4 9 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111440_111d69_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11143c_111e2e_1116de : Checked Allowed p11143c_111e2e_1116de := by
  apply Checked.row row11143c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((sarR64Effect 0x11143c 4 9 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111440_111e2e_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11143c_111e7a_1116de : Checked Allowed p11143c_111e7a_1116de := by
  apply Checked.row row11143c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((sarR64Effect 0x11143c 4 9 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111440_111e7a_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111440_111d1c_1115e6 : Checked Allowed p111440_111d1c_1115e6 := by
  apply Checked.row row111440
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x111440 9 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111443_111d1c_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111440_111d69_1115e6 : Checked Allowed p111440_111d69_1115e6 := by
  apply Checked.row row111440
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x111440 9 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111443_111d69_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111440_111e2e_1116de : Checked Allowed p111440_111e2e_1116de := by
  apply Checked.row row111440
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x111440 9 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111443_111e2e_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111440_111e7a_1116de : Checked Allowed p111440_111e7a_1116de := by
  apply Checked.row row111440
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x111440 9 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111443_111e7a_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111443_111d1c_1115e6 : Checked Allowed p111443_111d1c_1115e6 := by
  apply Checked.row row111443
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((notR64Effect 0x111443 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111446_111d1c_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111443_111d69_1115e6 : Checked Allowed p111443_111d69_1115e6 := by
  apply Checked.row row111443
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((notR64Effect 0x111443 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111446_111d69_1115e6, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111443_111e2e_1116de : Checked Allowed p111443_111e2e_1116de := by
  apply Checked.row row111443
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((notR64Effect 0x111443 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111446_111e2e_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111443_111e7a_1116de : Checked Allowed p111443_111e7a_1116de := by
  apply Checked.row row111443
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((notR64Effect 0x111443 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111446_111e7a_1116de, ⟨points019,List.mem_of_getElem? (i := 19) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111446_111d1c_1115e6 : Checked Allowed p111446_111d1c_1115e6 := by
  apply Checked.row row111446
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111446 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111449_111d1c_1115e6, ⟨points020,List.mem_of_getElem? (i := 20) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111446_111d69_1115e6 : Checked Allowed p111446_111d69_1115e6 := by
  apply Checked.row row111446
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111446 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111449_111d69_1115e6, ⟨points020,List.mem_of_getElem? (i := 20) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111446_111e2e_1116de : Checked Allowed p111446_111e2e_1116de := by
  apply Checked.row row111446
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111446 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111449_111e2e_1116de, ⟨points020,List.mem_of_getElem? (i := 20) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111446_111e7a_1116de : Checked Allowed p111446_111e7a_1116de := by
  apply Checked.row row111446
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR64R64Effect 0x111446 2 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111449_111e7a_1116de, ⟨points020,List.mem_of_getElem? (i := 20) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage019 : ∀ pt ∈ points019, Checked Allowed pt := by
  simp only [points019, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p11142f_111d1c_1115e6, checked_p11142f_111d69_1115e6, checked_p11142f_111e2e_1116de, checked_p11142f_111e7a_1116de, checked_p111432_111d1c_1115e6, checked_p111432_111d69_1115e6, checked_p111432_111e2e_1116de, checked_p111432_111e7a_1116de, checked_p111436_111d1c_1115e6, checked_p111436_111d69_1115e6, checked_p111436_111e2e_1116de, checked_p111436_111e7a_1116de, checked_p111439_111d1c_1115e6, checked_p111439_111d69_1115e6, checked_p111439_111e2e_1116de, checked_p111439_111e7a_1116de, checked_p11143c_111d1c_1115e6, checked_p11143c_111d69_1115e6, checked_p11143c_111e2e_1116de, checked_p11143c_111e7a_1116de, checked_p111440_111d1c_1115e6, checked_p111440_111d69_1115e6, checked_p111440_111e2e_1116de, checked_p111440_111e7a_1116de, checked_p111443_111d1c_1115e6, checked_p111443_111d69_1115e6, checked_p111443_111e2e_1116de, checked_p111443_111e7a_1116de, checked_p111446_111d1c_1115e6, checked_p111446_111d69_1115e6, checked_p111446_111e2e_1116de, checked_p111446_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
