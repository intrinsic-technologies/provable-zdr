-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page008

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1114eb_111d1c_1115e6 : Checked Allowed p1114eb_111d1c_1115e6 := by
  apply Checked.row row1114eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movzxR32R8Effect 0x1114eb 3 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114ee_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114eb_111d69_1115e6 : Checked Allowed p1114eb_111d69_1115e6 := by
  apply Checked.row row1114eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movzxR32R8Effect 0x1114eb 3 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114ee_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114eb_111e2e_1116de : Checked Allowed p1114eb_111e2e_1116de := by
  apply Checked.row row1114eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movzxR32R8Effect 0x1114eb 3 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114ee_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114eb_111e7a_1116de : Checked Allowed p1114eb_111e7a_1116de := by
  apply Checked.row row1114eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movzxR32R8Effect 0x1114eb 3 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114ee_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114ee_111d1c_1115e6 : Checked Allowed p1114ee_111d1c_1115e6 := by
  apply Checked.row row1114ee
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR32Imm32Effect 0x1114ee 6 13 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1114f4_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114ee_111d69_1115e6 : Checked Allowed p1114ee_111d69_1115e6 := by
  apply Checked.row row1114ee
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR32Imm32Effect 0x1114ee 6 13 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1114f4_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114ee_111e2e_1116de : Checked Allowed p1114ee_111e2e_1116de := by
  apply Checked.row row1114ee
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR32Imm32Effect 0x1114ee 6 13 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1114f4_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114ee_111e7a_1116de : Checked Allowed p1114ee_111e7a_1116de := by
  apply Checked.row row1114ee
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR32Imm32Effect 0x1114ee 6 13 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1114f4_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f4_111d1c_1115e6 : Checked Allowed p1114f4_111d1c_1115e6 := by
  apply Checked.row row1114f4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags (condHolds 4) (cmovR32R32Effect 0x1114f4 4 1 13)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114f8_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f4_111d69_1115e6 : Checked Allowed p1114f4_111d69_1115e6 := by
  apply Checked.row row1114f4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags (condHolds 4) (cmovR32R32Effect 0x1114f4 4 1 13)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114f8_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f4_111e2e_1116de : Checked Allowed p1114f4_111e2e_1116de := by
  apply Checked.row row1114f4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags (condHolds 4) (cmovR32R32Effect 0x1114f4 4 1 13)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114f8_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f4_111e7a_1116de : Checked Allowed p1114f4_111e7a_1116de := by
  apply Checked.row row1114f4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags (condHolds 4) (cmovR32R32Effect 0x1114f4 4 1 13)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114f8_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f8_111d1c_1115e6 : Checked Allowed p1114f8_111d1c_1115e6 := by
  apply Checked.row row1114f8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((movR64R64Effect 0x1114f8 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fb_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f8_111d69_1115e6 : Checked Allowed p1114f8_111d69_1115e6 := by
  apply Checked.row row1114f8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((movR64R64Effect 0x1114f8 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fb_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f8_111e2e_1116de : Checked Allowed p1114f8_111e2e_1116de := by
  apply Checked.row row1114f8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((movR64R64Effect 0x1114f8 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fb_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114f8_111e7a_1116de : Checked Allowed p1114f8_111e7a_1116de := by
  apply Checked.row row1114f8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((movR64R64Effect 0x1114f8 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fb_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fb_111d1c_1115e6 : Checked Allowed p1114fb_111d1c_1115e6 := by
  apply Checked.row row1114fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((negR64Effect 0x1114fb 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fe_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fb_111d69_1115e6 : Checked Allowed p1114fb_111d69_1115e6 := by
  apply Checked.row row1114fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((negR64Effect 0x1114fb 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fe_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fb_111e2e_1116de : Checked Allowed p1114fb_111e2e_1116de := by
  apply Checked.row row1114fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((negR64Effect 0x1114fb 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fe_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fb_111e7a_1116de : Checked Allowed p1114fb_111e7a_1116de := by
  apply Checked.row row1114fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((negR64Effect 0x1114fb 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1114fe_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fe_111d1c_1115e6 : Checked Allowed p1114fe_111d1c_1115e6 := by
  apply Checked.row row1114fe
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR32Imm32Effect 0x1114fe 6 14 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111504_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fe_111d69_1115e6 : Checked Allowed p1114fe_111d69_1115e6 := by
  apply Checked.row row1114fe
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR32Imm32Effect 0x1114fe 6 14 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111504_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fe_111e2e_1116de : Checked Allowed p1114fe_111e2e_1116de := by
  apply Checked.row row1114fe
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR32Imm32Effect 0x1114fe 6 14 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111504_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114fe_111e7a_1116de : Checked Allowed p1114fe_111e7a_1116de := by
  apply Checked.row row1114fe
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR32Imm32Effect 0x1114fe 6 14 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111504_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111504_111d1c_1115e6 : Checked Allowed p111504_111d1c_1115e6 := by
  apply Checked.row row111504
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111504 14 8)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111507_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111504_111d69_1115e6 : Checked Allowed p111504_111d69_1115e6 := by
  apply Checked.row row111504
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111504 14 8)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111507_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111504_111e2e_1116de : Checked Allowed p111504_111e2e_1116de := by
  apply Checked.row row111504
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111504 14 8)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111507_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111504_111e7a_1116de : Checked Allowed p111504_111e7a_1116de := by
  apply Checked.row row111504
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x111504 14 8)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111507_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111507_111d1c_1115e6 : Checked Allowed p111507_111d1c_1115e6 := by
  apply Checked.row row111507
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((movR32Imm32Effect 0x111507 6 11 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11150d_111d1c_1115e6, ⟨points027,List.mem_of_getElem? (i := 27) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111507_111d69_1115e6 : Checked Allowed p111507_111d69_1115e6 := by
  apply Checked.row row111507
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((movR32Imm32Effect 0x111507 6 11 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11150d_111d69_1115e6, ⟨points027,List.mem_of_getElem? (i := 27) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111507_111e2e_1116de : Checked Allowed p111507_111e2e_1116de := by
  apply Checked.row row111507
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((movR32Imm32Effect 0x111507 6 11 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11150d_111e2e_1116de, ⟨points027,List.mem_of_getElem? (i := 27) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111507_111e7a_1116de : Checked Allowed p111507_111e7a_1116de := by
  apply Checked.row row111507
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((movR32Imm32Effect 0x111507 6 11 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11150d_111e7a_1116de, ⟨points027,List.mem_of_getElem? (i := 27) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage026 : ∀ pt ∈ points026, Checked Allowed pt := by
  simp only [points026, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1114eb_111d1c_1115e6, checked_p1114eb_111d69_1115e6, checked_p1114eb_111e2e_1116de, checked_p1114eb_111e7a_1116de, checked_p1114ee_111d1c_1115e6, checked_p1114ee_111d69_1115e6, checked_p1114ee_111e2e_1116de, checked_p1114ee_111e7a_1116de, checked_p1114f4_111d1c_1115e6, checked_p1114f4_111d69_1115e6, checked_p1114f4_111e2e_1116de, checked_p1114f4_111e7a_1116de, checked_p1114f8_111d1c_1115e6, checked_p1114f8_111d69_1115e6, checked_p1114f8_111e2e_1116de, checked_p1114f8_111e7a_1116de, checked_p1114fb_111d1c_1115e6, checked_p1114fb_111d69_1115e6, checked_p1114fb_111e2e_1116de, checked_p1114fb_111e7a_1116de, checked_p1114fe_111d1c_1115e6, checked_p1114fe_111d69_1115e6, checked_p1114fe_111e2e_1116de, checked_p1114fe_111e7a_1116de, checked_p111504_111d1c_1115e6, checked_p111504_111d69_1115e6, checked_p111504_111e2e_1116de, checked_p111504_111e7a_1116de, checked_p111507_111d1c_1115e6, checked_p111507_111d69_1115e6, checked_p111507_111e2e_1116de, checked_p111507_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
