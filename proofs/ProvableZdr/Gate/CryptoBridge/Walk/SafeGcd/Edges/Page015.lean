-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page005

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1113c4_111d1c_1115e6 : Checked Allowed p1113c4_111d1c_1115e6 := by
  apply Checked.row row1113c4
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113c4 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movzxR32M8Effect 0x1113c4 5 15 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113c9_111d1c_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113c4_111d69_1115e6 : Checked Allowed p1113c4_111d69_1115e6 := by
  apply Checked.row row1113c4
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113c4 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movzxR32M8Effect 0x1113c4 5 15 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113c9_111d69_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113c4_111e2e_1116de : Checked Allowed p1113c4_111e2e_1116de := by
  apply Checked.row row1113c4
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113c4 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movzxR32M8Effect 0x1113c4 5 15 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113c9_111e2e_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113c4_111e7a_1116de : Checked Allowed p1113c4_111e7a_1116de := by
  apply Checked.row row1113c4
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113c4 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movzxR32M8Effect 0x1113c4 5 15 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113c9_111e7a_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113c9_111d1c_1115e6 : Checked Allowed p1113c9_111d1c_1115e6 := by
  apply Checked.row row1113c9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((negR64Effect 0x1113c9 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cc_111d1c_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113c9_111d69_1115e6 : Checked Allowed p1113c9_111d69_1115e6 := by
  apply Checked.row row1113c9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((negR64Effect 0x1113c9 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cc_111d69_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113c9_111e2e_1116de : Checked Allowed p1113c9_111e2e_1116de := by
  apply Checked.row row1113c9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((negR64Effect 0x1113c9 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cc_111e2e_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113c9_111e7a_1116de : Checked Allowed p1113c9_111e7a_1116de := by
  apply Checked.row row1113c9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((negR64Effect 0x1113c9 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cc_111e7a_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cc_111d1c_1115e6 : Checked Allowed p1113cc_111d1c_1115e6 := by
  apply Checked.row row1113cc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x1113cc 15 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cf_111d1c_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cc_111d69_1115e6 : Checked Allowed p1113cc_111d69_1115e6 := by
  apply Checked.row row1113cc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x1113cc 15 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cf_111d69_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cc_111e2e_1116de : Checked Allowed p1113cc_111e2e_1116de := by
  apply Checked.row row1113cc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x1113cc 15 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cf_111e2e_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cc_111e7a_1116de : Checked Allowed p1113cc_111e7a_1116de := by
  apply Checked.row row1113cc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x1113cc 15 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113cf_111e7a_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cf_111d1c_1115e6 : Checked Allowed p1113cf_111d1c_1115e6 := by
  apply Checked.row row1113cf
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((xorR64R64Effect 0x1113cf 15 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113d2_111d1c_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cf_111d69_1115e6 : Checked Allowed p1113cf_111d69_1115e6 := by
  apply Checked.row row1113cf
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((xorR64R64Effect 0x1113cf 15 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113d2_111d69_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cf_111e2e_1116de : Checked Allowed p1113cf_111e2e_1116de := by
  apply Checked.row row1113cf
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((xorR64R64Effect 0x1113cf 15 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113d2_111e2e_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113cf_111e7a_1116de : Checked Allowed p1113cf_111e7a_1116de := by
  apply Checked.row row1113cf
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((xorR64R64Effect 0x1113cf 15 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1113d2_111e7a_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d2_111d1c_1115e6 : Checked Allowed p1113d2_111d1c_1115e6 := by
  apply Checked.row row1113d2
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113d2 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,1⟩)).writes s (((movM8R8Effect 0x1113d2 4 11 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1113d6_111d1c_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d2_111d69_1115e6 : Checked Allowed p1113d2_111d69_1115e6 := by
  apply Checked.row row1113d2
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113d2 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,1⟩)).writes s (((movM8R8Effect 0x1113d2 4 11 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1113d6_111d69_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d2_111e2e_1116de : Checked Allowed p1113d2_111e2e_1116de := by
  apply Checked.row row1113d2
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113d2 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,1⟩)).writes s (((movM8R8Effect 0x1113d2 4 11 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1113d6_111e2e_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d2_111e7a_1116de : Checked Allowed p1113d2_111e7a_1116de := by
  apply Checked.row row1113d2
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1113d2 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,1⟩)).writes s (((movM8R8Effect 0x1113d2 4 11 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1113d6_111e7a_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d6_111d1c_1115e6 : Checked Allowed p1113d6_111d1c_1115e6 := by
  apply Checked.row row1113d6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d6 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113d9_111d1c_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d6_111d69_1115e6 : Checked Allowed p1113d6_111d69_1115e6 := by
  apply Checked.row row1113d6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d6 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113d9_111d69_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d6_111e2e_1116de : Checked Allowed p1113d6_111e2e_1116de := by
  apply Checked.row row1113d6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d6 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113d9_111e2e_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d6_111e7a_1116de : Checked Allowed p1113d6_111e7a_1116de := by
  apply Checked.row row1113d6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d6 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113d9_111e7a_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d9_111d1c_1115e6 : Checked Allowed p1113d9_111d1c_1115e6 := by
  apply Checked.row row1113d9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d9 0 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113dc_111d1c_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d9_111d69_1115e6 : Checked Allowed p1113d9_111d69_1115e6 := by
  apply Checked.row row1113d9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d9 0 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113dc_111d69_1115e6, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d9_111e2e_1116de : Checked Allowed p1113d9_111e2e_1116de := by
  apply Checked.row row1113d9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d9 0 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113dc_111e2e_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113d9_111e7a_1116de : Checked Allowed p1113d9_111e7a_1116de := by
  apply Checked.row row1113d9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1113d9 0 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113dc_111e7a_1116de, ⟨points015,List.mem_of_getElem? (i := 15) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113dc_111d1c_1115e6 : Checked Allowed p1113dc_111d1c_1115e6 := by
  apply Checked.row row1113dc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR64R64Effect 0x1113dc 0 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113df_111d1c_1115e6, ⟨points016,List.mem_of_getElem? (i := 16) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113dc_111d69_1115e6 : Checked Allowed p1113dc_111d69_1115e6 := by
  apply Checked.row row1113dc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR64R64Effect 0x1113dc 0 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113df_111d69_1115e6, ⟨points016,List.mem_of_getElem? (i := 16) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113dc_111e2e_1116de : Checked Allowed p1113dc_111e2e_1116de := by
  apply Checked.row row1113dc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR64R64Effect 0x1113dc 0 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113df_111e2e_1116de, ⟨points016,List.mem_of_getElem? (i := 16) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1113dc_111e7a_1116de : Checked Allowed p1113dc_111e7a_1116de := by
  apply Checked.row row1113dc
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR64R64Effect 0x1113dc 0 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1113df_111e7a_1116de, ⟨points016,List.mem_of_getElem? (i := 16) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage015 : ∀ pt ∈ points015, Checked Allowed pt := by
  simp only [points015, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1113c4_111d1c_1115e6, checked_p1113c4_111d69_1115e6, checked_p1113c4_111e2e_1116de, checked_p1113c4_111e7a_1116de, checked_p1113c9_111d1c_1115e6, checked_p1113c9_111d69_1115e6, checked_p1113c9_111e2e_1116de, checked_p1113c9_111e7a_1116de, checked_p1113cc_111d1c_1115e6, checked_p1113cc_111d69_1115e6, checked_p1113cc_111e2e_1116de, checked_p1113cc_111e7a_1116de, checked_p1113cf_111d1c_1115e6, checked_p1113cf_111d69_1115e6, checked_p1113cf_111e2e_1116de, checked_p1113cf_111e7a_1116de, checked_p1113d2_111d1c_1115e6, checked_p1113d2_111d69_1115e6, checked_p1113d2_111e2e_1116de, checked_p1113d2_111e7a_1116de, checked_p1113d6_111d1c_1115e6, checked_p1113d6_111d69_1115e6, checked_p1113d6_111e2e_1116de, checked_p1113d6_111e7a_1116de, checked_p1113d9_111d1c_1115e6, checked_p1113d9_111d69_1115e6, checked_p1113d9_111e2e_1116de, checked_p1113d9_111e7a_1116de, checked_p1113dc_111d1c_1115e6, checked_p1113dc_111d69_1115e6, checked_p1113dc_111e2e_1116de, checked_p1113dc_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
