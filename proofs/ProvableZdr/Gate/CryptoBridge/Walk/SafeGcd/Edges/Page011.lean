-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page003

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111351_111d1c_1115e6 : Checked Allowed p111351_111d1c_1115e6 := by
  apply Checked.row row111351
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((movR32Imm32Effect 0x111351 6 8 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111357_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111351_111d69_1115e6 : Checked Allowed p111351_111d69_1115e6 := by
  apply Checked.row row111351
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((movR32Imm32Effect 0x111351 6 8 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111357_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111351_111e2e_1116de : Checked Allowed p111351_111e2e_1116de := by
  apply Checked.row row111351
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((movR32Imm32Effect 0x111351 6 8 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111357_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111351_111e7a_1116de : Checked Allowed p111351_111e7a_1116de := by
  apply Checked.row row111351
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((movR32Imm32Effect 0x111351 6 8 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111357_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111357_111d1c_1115e6 : Checked Allowed p111357_111d1c_1115e6 := by
  apply Checked.row row111357
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111357 8 6)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p11135a_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111357_111d69_1115e6 : Checked Allowed p111357_111d69_1115e6 := by
  apply Checked.row row111357
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111357 8 6)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p11135a_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111357_111e2e_1116de : Checked Allowed p111357_111e2e_1116de := by
  apply Checked.row row111357
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111357 8 6)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p11135a_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111357_111e7a_1116de : Checked Allowed p111357_111e7a_1116de := by
  apply Checked.row row111357
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111357 8 6)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p11135a_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135a_111d1c_1115e6 : Checked Allowed p11135a_111d1c_1115e6 := by
  apply Checked.row row11135a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR32Imm32Effect 0x11135a 5 2 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11135f_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135a_111d69_1115e6 : Checked Allowed p11135a_111d69_1115e6 := by
  apply Checked.row row11135a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR32Imm32Effect 0x11135a 5 2 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11135f_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135a_111e2e_1116de : Checked Allowed p11135a_111e2e_1116de := by
  apply Checked.row row11135a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR32Imm32Effect 0x11135a 5 2 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11135f_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135a_111e7a_1116de : Checked Allowed p11135a_111e7a_1116de := by
  apply Checked.row row11135a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((movR32Imm32Effect 0x11135a 5 2 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11135f_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135f_111d1c_1115e6 : Checked Allowed p11135f_111d1c_1115e6 := by
  apply Checked.row row11135f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11135f 2 0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111362_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135f_111d69_1115e6 : Checked Allowed p11135f_111d69_1115e6 := by
  apply Checked.row row11135f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11135f 2 0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111362_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135f_111e2e_1116de : Checked Allowed p11135f_111e2e_1116de := by
  apply Checked.row row11135f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11135f 2 0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111362_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11135f_111e7a_1116de : Checked Allowed p11135f_111e7a_1116de := by
  apply Checked.row row11135f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11135f 2 0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111362_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111362_111d1c_1115e6 : Checked Allowed p111362_111d1c_1115e6 := by
  apply Checked.row row111362
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111362 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,1⟩)).writes s (((atFlags (condHolds 3) (setccM8Effect 0x111362 4 (.sib 4 none 0 .none))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111366_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111362_111d69_1115e6 : Checked Allowed p111362_111d69_1115e6 := by
  apply Checked.row row111362
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111362 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,1⟩)).writes s (((atFlags (condHolds 3) (setccM8Effect 0x111362 4 (.sib 4 none 0 .none))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111366_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111362_111e2e_1116de : Checked Allowed p111362_111e2e_1116de := by
  apply Checked.row row111362
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111362 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,1⟩)).writes s (((atFlags (condHolds 3) (setccM8Effect 0x111362 4 (.sib 4 none 0 .none))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111366_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111362_111e7a_1116de : Checked Allowed p111362_111e7a_1116de := by
  apply Checked.row row111362
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111362 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,1⟩)).writes s (((atFlags (condHolds 3) (setccM8Effect 0x111362 4 (.sib 4 none 0 .none))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111366_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111366_111d1c_1115e6 : Checked Allowed p111366_111d1c_1115e6 := by
  apply Checked.row row111366
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x111366 6 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111369_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111366_111d69_1115e6 : Checked Allowed p111366_111d69_1115e6 := by
  apply Checked.row row111366
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x111366 6 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111369_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111366_111e2e_1116de : Checked Allowed p111366_111e2e_1116de := by
  apply Checked.row row111366
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x111366 6 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111369_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111366_111e7a_1116de : Checked Allowed p111366_111e7a_1116de := by
  apply Checked.row row111366
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x111366 6 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111369_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111369_111d1c_1115e6 : Checked Allowed p111369_111d1c_1115e6 := by
  apply Checked.row row111369
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111369 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111369 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11136d_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111369_111d69_1115e6 : Checked Allowed p111369_111d69_1115e6 := by
  apply Checked.row row111369
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111369 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111369 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11136d_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111369_111e2e_1116de : Checked Allowed p111369_111e2e_1116de := by
  apply Checked.row row111369
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111369 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111369 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11136d_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111369_111e7a_1116de : Checked Allowed p111369_111e7a_1116de := by
  apply Checked.row row111369
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111369 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111369 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11136d_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11136d_111d1c_1115e6 : Checked Allowed p11136d_111d1c_1115e6 := by
  apply Checked.row row11136d
  ·
    apply OperandAt.region .stack 168 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x38)) (0x11136d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 168#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,168,8⟩)).writes s (((movM64R64Effect 0x11136d 6 (.sib 4 none 0 (.d8 0x38))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111372_111d1c_1115e6, ⟨points012,List.mem_of_getElem? (i := 12) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,168,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11136d_111d69_1115e6 : Checked Allowed p11136d_111d69_1115e6 := by
  apply Checked.row row11136d
  ·
    apply OperandAt.region .stack 168 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x38)) (0x11136d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 168#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,168,8⟩)).writes s (((movM64R64Effect 0x11136d 6 (.sib 4 none 0 (.d8 0x38))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111372_111d69_1115e6, ⟨points012,List.mem_of_getElem? (i := 12) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,168,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11136d_111e2e_1116de : Checked Allowed p11136d_111e2e_1116de := by
  apply Checked.row row11136d
  ·
    apply OperandAt.region .stack 56 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x38)) (0x11136d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 56#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,56,8⟩)).writes s (((movM64R64Effect 0x11136d 6 (.sib 4 none 0 (.d8 0x38))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111372_111e2e_1116de, ⟨points012,List.mem_of_getElem? (i := 12) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,56,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11136d_111e7a_1116de : Checked Allowed p11136d_111e7a_1116de := by
  apply Checked.row row11136d
  ·
    apply OperandAt.region .stack 56 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x38)) (0x11136d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 56#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,56,8⟩)).writes s (((movM64R64Effect 0x11136d 6 (.sib 4 none 0 (.d8 0x38))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111372_111e7a_1116de, ⟨points012,List.mem_of_getElem? (i := 12) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,56,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage011 : ∀ pt ∈ points011, Checked Allowed pt := by
  simp only [points011, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111351_111d1c_1115e6, checked_p111351_111d69_1115e6, checked_p111351_111e2e_1116de, checked_p111351_111e7a_1116de, checked_p111357_111d1c_1115e6, checked_p111357_111d69_1115e6, checked_p111357_111e2e_1116de, checked_p111357_111e7a_1116de, checked_p11135a_111d1c_1115e6, checked_p11135a_111d69_1115e6, checked_p11135a_111e2e_1116de, checked_p11135a_111e7a_1116de, checked_p11135f_111d1c_1115e6, checked_p11135f_111d69_1115e6, checked_p11135f_111e2e_1116de, checked_p11135f_111e7a_1116de, checked_p111362_111d1c_1115e6, checked_p111362_111d69_1115e6, checked_p111362_111e2e_1116de, checked_p111362_111e7a_1116de, checked_p111366_111d1c_1115e6, checked_p111366_111d69_1115e6, checked_p111366_111e2e_1116de, checked_p111366_111e7a_1116de, checked_p111369_111d1c_1115e6, checked_p111369_111d69_1115e6, checked_p111369_111e2e_1116de, checked_p111369_111e7a_1116de, checked_p11136d_111d1c_1115e6, checked_p11136d_111d69_1115e6, checked_p11136d_111e2e_1116de, checked_p11136d_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
