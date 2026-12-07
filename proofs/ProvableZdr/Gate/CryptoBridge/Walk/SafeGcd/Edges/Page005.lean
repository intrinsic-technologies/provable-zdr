-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page001

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p11129c_111d1c_1115e6 : Checked Allowed p11129c_111d1c_1115e6 := by
  apply Checked.row row11129c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR64R64Effect 0x11129c 5 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11129f_111d1c_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11129c_111d69_1115e6 : Checked Allowed p11129c_111d69_1115e6 := by
  apply Checked.row row11129c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR64R64Effect 0x11129c 5 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11129f_111d69_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11129c_111e2e_1116de : Checked Allowed p11129c_111e2e_1116de := by
  apply Checked.row row11129c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR64R64Effect 0x11129c 5 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11129f_111e2e_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11129c_111e7a_1116de : Checked Allowed p11129c_111e7a_1116de := by
  apply Checked.row row11129c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR64R64Effect 0x11129c 5 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11129f_111e7a_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11129f_111d1c_1115e6 : Checked Allowed p11129f_111d1c_1115e6 := by
  apply Checked.row row11129f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x11129f 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a2_111d1c_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11129f_111d69_1115e6 : Checked Allowed p11129f_111d69_1115e6 := by
  apply Checked.row row11129f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x11129f 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a2_111d69_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11129f_111e2e_1116de : Checked Allowed p11129f_111e2e_1116de := by
  apply Checked.row row11129f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x11129f 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a2_111e2e_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11129f_111e7a_1116de : Checked Allowed p11129f_111e7a_1116de := by
  apply Checked.row row11129f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x11129f 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a2_111e7a_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a2_111d1c_1115e6 : Checked Allowed p1112a2_111d1c_1115e6 := by
  apply Checked.row row1112a2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((andR64R64Effect 0x1112a2 13 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a5_111d1c_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a2_111d69_1115e6 : Checked Allowed p1112a2_111d69_1115e6 := by
  apply Checked.row row1112a2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((andR64R64Effect 0x1112a2 13 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a5_111d69_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a2_111e2e_1116de : Checked Allowed p1112a2_111e2e_1116de := by
  apply Checked.row row1112a2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((andR64R64Effect 0x1112a2 13 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a5_111e2e_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a2_111e7a_1116de : Checked Allowed p1112a2_111e7a_1116de := by
  apply Checked.row row1112a2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((andR64R64Effect 0x1112a2 13 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112a5_111e7a_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a5_111d1c_1115e6 : Checked Allowed p1112a5_111d1c_1115e6 := by
  apply Checked.row row1112a5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112a5 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112a8_111d1c_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a5_111d69_1115e6 : Checked Allowed p1112a5_111d69_1115e6 := by
  apply Checked.row row1112a5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112a5 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112a8_111d69_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a5_111e2e_1116de : Checked Allowed p1112a5_111e2e_1116de := by
  apply Checked.row row1112a5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112a5 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112a8_111e2e_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a5_111e7a_1116de : Checked Allowed p1112a5_111e7a_1116de := by
  apply Checked.row row1112a5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1112a5 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1112a8_111e7a_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a8_111d1c_1115e6 : Checked Allowed p1112a8_111d1c_1115e6 := by
  apply Checked.row row1112a8
  ·
    apply OperandAt.region .stack 424 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x1112a8 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 424#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112a8 4 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112ac_111d1c_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a8_111d69_1115e6 : Checked Allowed p1112a8_111d69_1115e6 := by
  apply Checked.row row1112a8
  ·
    apply OperandAt.region .stack 424 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x1112a8 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 424#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112a8 4 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112ac_111d69_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a8_111e2e_1116de : Checked Allowed p1112a8_111e2e_1116de := by
  apply Checked.row row1112a8
  ·
    apply OperandAt.region .stack 512 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x1112a8 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 512#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112a8 4 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112ac_111e2e_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112a8_111e7a_1116de : Checked Allowed p1112a8_111e7a_1116de := by
  apply Checked.row row1112a8
  ·
    apply OperandAt.region .stack 512 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x1112a8 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 512#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1112a8 4 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p1112ac_111e7a_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112ac_111d1c_1115e6 : Checked Allowed p1112ac_111d1c_1115e6 := by
  apply Checked.row row1112ac
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x1112ac 3 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112af_111d1c_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112ac_111d69_1115e6 : Checked Allowed p1112ac_111d69_1115e6 := by
  apply Checked.row row1112ac
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x1112ac 3 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112af_111d69_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112ac_111e2e_1116de : Checked Allowed p1112ac_111e2e_1116de := by
  apply Checked.row row1112ac
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x1112ac 3 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112af_111e2e_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112ac_111e7a_1116de : Checked Allowed p1112ac_111e7a_1116de := by
  apply Checked.row row1112ac
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x1112ac 3 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1112af_111e7a_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112af_111d1c_1115e6 : Checked Allowed p1112af_111d1c_1115e6 := by
  apply Checked.row row1112af
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1112af 1 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112b2_111d1c_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112af_111d69_1115e6 : Checked Allowed p1112af_111d69_1115e6 := by
  apply Checked.row row1112af
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1112af 1 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112b2_111d69_1115e6, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112af_111e2e_1116de : Checked Allowed p1112af_111e2e_1116de := by
  apply Checked.row row1112af
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1112af 1 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112b2_111e2e_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112af_111e7a_1116de : Checked Allowed p1112af_111e7a_1116de := by
  apply Checked.row row1112af
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1112af 1 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1112b2_111e7a_1116de, ⟨points005,List.mem_of_getElem? (i := 5) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b2_111d1c_1115e6 : Checked Allowed p1112b2_111d1c_1115e6 := by
  apply Checked.row row1112b2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((xorR64R64Effect 0x1112b2 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112b5_111d1c_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b2_111d69_1115e6 : Checked Allowed p1112b2_111d69_1115e6 := by
  apply Checked.row row1112b2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((xorR64R64Effect 0x1112b2 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112b5_111d69_1115e6, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b2_111e2e_1116de : Checked Allowed p1112b2_111e2e_1116de := by
  apply Checked.row row1112b2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((xorR64R64Effect 0x1112b2 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112b5_111e2e_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1112b2_111e7a_1116de : Checked Allowed p1112b2_111e7a_1116de := by
  apply Checked.row row1112b2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((xorR64R64Effect 0x1112b2 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p1112b5_111e7a_1116de, ⟨points006,List.mem_of_getElem? (i := 6) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage005 : ∀ pt ∈ points005, Checked Allowed pt := by
  simp only [points005, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p11129c_111d1c_1115e6, checked_p11129c_111d69_1115e6, checked_p11129c_111e2e_1116de, checked_p11129c_111e7a_1116de, checked_p11129f_111d1c_1115e6, checked_p11129f_111d69_1115e6, checked_p11129f_111e2e_1116de, checked_p11129f_111e7a_1116de, checked_p1112a2_111d1c_1115e6, checked_p1112a2_111d69_1115e6, checked_p1112a2_111e2e_1116de, checked_p1112a2_111e7a_1116de, checked_p1112a5_111d1c_1115e6, checked_p1112a5_111d69_1115e6, checked_p1112a5_111e2e_1116de, checked_p1112a5_111e7a_1116de, checked_p1112a8_111d1c_1115e6, checked_p1112a8_111d69_1115e6, checked_p1112a8_111e2e_1116de, checked_p1112a8_111e7a_1116de, checked_p1112ac_111d1c_1115e6, checked_p1112ac_111d69_1115e6, checked_p1112ac_111e2e_1116de, checked_p1112ac_111e7a_1116de, checked_p1112af_111d1c_1115e6, checked_p1112af_111d69_1115e6, checked_p1112af_111e2e_1116de, checked_p1112af_111e7a_1116de, checked_p1112b2_111d1c_1115e6, checked_p1112b2_111d69_1115e6, checked_p1112b2_111e2e_1116de, checked_p1112b2_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
