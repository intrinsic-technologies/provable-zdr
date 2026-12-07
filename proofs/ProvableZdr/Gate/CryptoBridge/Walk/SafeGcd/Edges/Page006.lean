-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page002

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1112b5_111d1c_1115e6 : Checked Allowed p1112b5_111d1c_1115e6 := by
  apply Checked.row row1112b5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x1112b5 9 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1112b8_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b5_111d69_1115e6 : Checked Allowed p1112b5_111d69_1115e6 := by
  apply Checked.row row1112b5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x1112b5 9 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1112b8_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b5_111e2e_1116de : Checked Allowed p1112b5_111e2e_1116de := by
  apply Checked.row row1112b5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x1112b5 9 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1112b8_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b5_111e7a_1116de : Checked Allowed p1112b5_111e7a_1116de := by
  apply Checked.row row1112b5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x1112b5 9 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1112b8_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b8_111d1c_1115e6 : Checked Allowed p1112b8_111d1c_1115e6 := by
  apply Checked.row row1112b8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112b8 12 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1112bb_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b8_111d69_1115e6 : Checked Allowed p1112b8_111d69_1115e6 := by
  apply Checked.row row1112b8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112b8 12 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1112bb_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b8_111e2e_1116de : Checked Allowed p1112b8_111e2e_1116de := by
  apply Checked.row row1112b8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112b8 12 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1112bb_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b8_111e7a_1116de : Checked Allowed p1112b8_111e7a_1116de := by
  apply Checked.row row1112b8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112b8 12 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1112bb_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112bb_111d1c_1115e6 : Checked Allowed p1112bb_111d1c_1115e6 := by
  apply Checked.row row1112bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112bb 3 5)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112be_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112bb_111d69_1115e6 : Checked Allowed p1112bb_111d69_1115e6 := by
  apply Checked.row row1112bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112bb 3 5)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112be_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112bb_111e2e_1116de : Checked Allowed p1112bb_111e2e_1116de := by
  apply Checked.row row1112bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112bb 3 5)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112be_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112bb_111e7a_1116de : Checked Allowed p1112bb_111e7a_1116de := by
  apply Checked.row row1112bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1112bb 3 5)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112be_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112be_111d1c_1115e6 : Checked Allowed p1112be_111d1c_1115e6 := by
  apply Checked.row row1112be
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x1112be 1 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112c2_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112be_111d69_1115e6 : Checked Allowed p1112be_111d69_1115e6 := by
  apply Checked.row row1112be
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x1112be 1 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112c2_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112be_111e2e_1116de : Checked Allowed p1112be_111e2e_1116de := by
  apply Checked.row row1112be
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x1112be 1 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112c2_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112be_111e7a_1116de : Checked Allowed p1112be_111e7a_1116de := by
  apply Checked.row row1112be
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x1112be 1 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112c2_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c2_111d1c_1115e6 : Checked Allowed p1112c2_111d1c_1115e6 := by
  apply Checked.row row1112c2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112c2 0 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112c5_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c2_111d69_1115e6 : Checked Allowed p1112c2_111d69_1115e6 := by
  apply Checked.row row1112c2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112c2 0 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112c5_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c2_111e2e_1116de : Checked Allowed p1112c2_111e2e_1116de := by
  apply Checked.row row1112c2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112c2 0 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112c5_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c2_111e7a_1116de : Checked Allowed p1112c2_111e7a_1116de := by
  apply Checked.row row1112c2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112c2 0 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112c5_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c5_111d1c_1115e6 : Checked Allowed p1112c5_111d1c_1115e6 := by
  apply Checked.row row1112c5
  ·
    apply OperandAt.region .stack 448 (by decide) (by decide)
    · intro s r old
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 448#64 := old ((.reg 11),(.relative .stack 448)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 11 .none) (0x1112c5 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 448#64 := by
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 448#64 := old ((.reg 11),(.relative .stack 448)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112c5 3 (.base 11 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112c8_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c5_111d69_1115e6 : Checked Allowed p1112c5_111d69_1115e6 := by
  apply Checked.row row1112c5
  ·
    apply OperandAt.region .stack 448 (by decide) (by decide)
    · intro s r old
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 448#64 := old ((.reg 11),(.relative .stack 448)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 11 .none) (0x1112c5 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 448#64 := by
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 448#64 := old ((.reg 11),(.relative .stack 448)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112c5 3 (.base 11 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112c8_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c5_111e2e_1116de : Checked Allowed p1112c5_111e2e_1116de := by
  apply Checked.row row1112c5
  ·
    apply OperandAt.region .stack 528 (by decide) (by decide)
    · intro s r old
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 528#64 := old ((.reg 11),(.relative .stack 528)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 11 .none) (0x1112c5 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 528#64 := by
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 528#64 := old ((.reg 11),(.relative .stack 528)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112c5 3 (.base 11 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112c8_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c5_111e7a_1116de : Checked Allowed p1112c5_111e7a_1116de := by
  apply Checked.row row1112c5
  ·
    apply OperandAt.region .stack 528 (by decide) (by decide)
    · intro s r old
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 528#64 := old ((.reg 11),(.relative .stack 528)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 11 .none) (0x1112c5 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 528#64 := by
      have vr11 : (r.GPR[gprIndex 11] : BitVec 64) = Area.stack.base s + 528#64 := old ((.reg 11),(.relative .stack 528)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 11]) 0#64 = _
      rw [vr11]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112c5 3 (.base 11 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112c8_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c8_111d1c_1115e6 : Checked Allowed p1112c8_111d1c_1115e6 := by
  apply Checked.row row1112c8
  ·
    apply OperandAt.region .stack 128 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1112c8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,128,8⟩)).writes s (((movM64R64Effect 0x1112c8 2 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112cd_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,128,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c8_111d69_1115e6 : Checked Allowed p1112c8_111d69_1115e6 := by
  apply Checked.row row1112c8
  ·
    apply OperandAt.region .stack 128 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1112c8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,128,8⟩)).writes s (((movM64R64Effect 0x1112c8 2 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112cd_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,128,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c8_111e2e_1116de : Checked Allowed p1112c8_111e2e_1116de := by
  apply Checked.row row1112c8
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1112c8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,16,8⟩)).writes s (((movM64R64Effect 0x1112c8 2 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112cd_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,16,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112c8_111e7a_1116de : Checked Allowed p1112c8_111e7a_1116de := by
  apply Checked.row row1112c8
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1112c8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,16,8⟩)).writes s (((movM64R64Effect 0x1112c8 2 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112cd_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,16,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112cd_111d1c_1115e6 : Checked Allowed p1112cd_111d1c_1115e6 := by
  apply Checked.row row1112cd
  ·
    apply OperandAt.region .stack 152 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x1112cd + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 152#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,152,8⟩)).writes s (((movM64R64Effect 0x1112cd 0 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112d2_111d1c_1115e6, ⟨points007,List.mem_of_getElem? (i := 7) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,152,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112cd_111d69_1115e6 : Checked Allowed p1112cd_111d69_1115e6 := by
  apply Checked.row row1112cd
  ·
    apply OperandAt.region .stack 152 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x1112cd + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 152#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,152,8⟩)).writes s (((movM64R64Effect 0x1112cd 0 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112d2_111d69_1115e6, ⟨points007,List.mem_of_getElem? (i := 7) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,152,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112cd_111e2e_1116de : Checked Allowed p1112cd_111e2e_1116de := by
  apply Checked.row row1112cd
  ·
    apply OperandAt.region .stack 40 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x1112cd + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 40#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,40,8⟩)).writes s (((movM64R64Effect 0x1112cd 0 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112d2_111e2e_1116de, ⟨points007,List.mem_of_getElem? (i := 7) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,40,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112cd_111e7a_1116de : Checked Allowed p1112cd_111e7a_1116de := by
  apply Checked.row row1112cd
  ·
    apply OperandAt.region .stack 40 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x1112cd + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 40#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,40,8⟩)).writes s (((movM64R64Effect 0x1112cd 0 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1112d2_111e7a_1116de, ⟨points007,List.mem_of_getElem? (i := 7) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,40,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage006 : ∀ pt ∈ points006, Checked Allowed pt := by
  simp only [points006, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1112b5_111d1c_1115e6, checked_p1112b5_111d69_1115e6, checked_p1112b5_111e2e_1116de, checked_p1112b5_111e7a_1116de, checked_p1112b8_111d1c_1115e6, checked_p1112b8_111d69_1115e6, checked_p1112b8_111e2e_1116de, checked_p1112b8_111e7a_1116de, checked_p1112bb_111d1c_1115e6, checked_p1112bb_111d69_1115e6, checked_p1112bb_111e2e_1116de, checked_p1112bb_111e7a_1116de, checked_p1112be_111d1c_1115e6, checked_p1112be_111d69_1115e6, checked_p1112be_111e2e_1116de, checked_p1112be_111e7a_1116de, checked_p1112c2_111d1c_1115e6, checked_p1112c2_111d69_1115e6, checked_p1112c2_111e2e_1116de, checked_p1112c2_111e7a_1116de, checked_p1112c5_111d1c_1115e6, checked_p1112c5_111d69_1115e6, checked_p1112c5_111e2e_1116de, checked_p1112c5_111e7a_1116de, checked_p1112c8_111d1c_1115e6, checked_p1112c8_111d69_1115e6, checked_p1112c8_111e2e_1116de, checked_p1112c8_111e7a_1116de, checked_p1112cd_111d1c_1115e6, checked_p1112cd_111d69_1115e6, checked_p1112cd_111e2e_1116de, checked_p1112cd_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
