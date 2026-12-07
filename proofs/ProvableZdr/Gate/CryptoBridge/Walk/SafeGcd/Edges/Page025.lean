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
theorem checked_p1114cd_111d1c_1115e6 : Checked Allowed p1114cd_111d1c_1115e6 := by
  apply Checked.row row1114cd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x1114cd 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d0_111d1c_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114cd_111d69_1115e6 : Checked Allowed p1114cd_111d69_1115e6 := by
  apply Checked.row row1114cd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x1114cd 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d0_111d69_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114cd_111e2e_1116de : Checked Allowed p1114cd_111e2e_1116de := by
  apply Checked.row row1114cd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x1114cd 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d0_111e2e_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114cd_111e7a_1116de : Checked Allowed p1114cd_111e7a_1116de := by
  apply Checked.row row1114cd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x1114cd 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d0_111e7a_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d0_111d1c_1115e6 : Checked Allowed p1114d0_111d1c_1115e6 := by
  apply Checked.row row1114d0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1114d0 1 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d3_111d1c_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d0_111d69_1115e6 : Checked Allowed p1114d0_111d69_1115e6 := by
  apply Checked.row row1114d0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1114d0 1 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d3_111d69_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d0_111e2e_1116de : Checked Allowed p1114d0_111e2e_1116de := by
  apply Checked.row row1114d0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1114d0 1 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d3_111e2e_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d0_111e7a_1116de : Checked Allowed p1114d0_111e7a_1116de := by
  apply Checked.row row1114d0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1114d0 1 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d3_111e7a_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d3_111d1c_1115e6 : Checked Allowed p1114d3_111d1c_1115e6 := by
  apply Checked.row row1114d3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((shrR64Effect 0x1114d3 4 1 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d7_111d1c_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d3_111d69_1115e6 : Checked Allowed p1114d3_111d69_1115e6 := by
  apply Checked.row row1114d3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((shrR64Effect 0x1114d3 4 1 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d7_111d69_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d3_111e2e_1116de : Checked Allowed p1114d3_111e2e_1116de := by
  apply Checked.row row1114d3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((shrR64Effect 0x1114d3 4 1 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d7_111e2e_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d3_111e7a_1116de : Checked Allowed p1114d3_111e7a_1116de := by
  apply Checked.row row1114d3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((shrR64Effect 0x1114d3 4 1 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114d7_111e7a_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d7_111d1c_1115e6 : Checked Allowed p1114d7_111d1c_1115e6 := by
  apply Checked.row row1114d7
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114d7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,8⟩)).writes s (((movM64R64Effect 0x1114d7 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1114db_111d1c_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d7_111d69_1115e6 : Checked Allowed p1114d7_111d69_1115e6 := by
  apply Checked.row row1114d7
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114d7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,8⟩)).writes s (((movM64R64Effect 0x1114d7 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1114db_111d69_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d7_111e2e_1116de : Checked Allowed p1114d7_111e2e_1116de := by
  apply Checked.row row1114d7
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114d7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,8⟩)).writes s (((movM64R64Effect 0x1114d7 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1114db_111e2e_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114d7_111e7a_1116de : Checked Allowed p1114d7_111e7a_1116de := by
  apply Checked.row row1114d7
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114d7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,8⟩)).writes s (((movM64R64Effect 0x1114d7 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1114db_111e7a_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114db_111d1c_1115e6 : Checked Allowed p1114db_111d1c_1115e6 := by
  apply Checked.row row1114db
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1114db 1 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114de_111d1c_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114db_111d69_1115e6 : Checked Allowed p1114db_111d69_1115e6 := by
  apply Checked.row row1114db
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1114db 1 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114de_111d69_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114db_111e2e_1116de : Checked Allowed p1114db_111e2e_1116de := by
  apply Checked.row row1114db
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1114db 1 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114de_111e2e_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114db_111e7a_1116de : Checked Allowed p1114db_111e7a_1116de := by
  apply Checked.row row1114db
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1114db 1 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114de_111e7a_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114de_111d1c_1115e6 : Checked Allowed p1114de_111d1c_1115e6 := by
  apply Checked.row row1114de
  ·
    apply OperandAt.region .stack 128 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1114de + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x1114de 5 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e3_111d1c_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114de_111d69_1115e6 : Checked Allowed p1114de_111d69_1115e6 := by
  apply Checked.row row1114de
  ·
    apply OperandAt.region .stack 128 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1114de + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x1114de 5 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e3_111d69_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114de_111e2e_1116de : Checked Allowed p1114de_111e2e_1116de := by
  apply Checked.row row1114de
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1114de + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x1114de 5 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e3_111e2e_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114de_111e7a_1116de : Checked Allowed p1114de_111e7a_1116de := by
  apply Checked.row row1114de
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1114de + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x1114de 5 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e3_111e7a_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e3_111d1c_1115e6 : Checked Allowed p1114e3_111d1c_1115e6 := by
  apply Checked.row row1114e3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR8Imm8Effect 0x1114e3 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e6_111d1c_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e3_111d69_1115e6 : Checked Allowed p1114e3_111d69_1115e6 := by
  apply Checked.row row1114e3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR8Imm8Effect 0x1114e3 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e6_111d69_1115e6, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e3_111e2e_1116de : Checked Allowed p1114e3_111e2e_1116de := by
  apply Checked.row row1114e3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR8Imm8Effect 0x1114e3 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e6_111e2e_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e3_111e7a_1116de : Checked Allowed p1114e3_111e7a_1116de := by
  apply Checked.row row1114e3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR8Imm8Effect 0x1114e3 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1114e6_111e7a_1116de, ⟨points025,List.mem_of_getElem? (i := 25) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e6_111d1c_1115e6 : Checked Allowed p1114e6_111d1c_1115e6 := by
  apply Checked.row row1114e6
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114e6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1114e6 5 64 (.sib 4 none 0 .none) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1114eb_111d1c_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e6_111d69_1115e6 : Checked Allowed p1114e6_111d69_1115e6 := by
  apply Checked.row row1114e6
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114e6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1114e6 5 64 (.sib 4 none 0 .none) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1114eb_111d69_1115e6, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e6_111e2e_1116de : Checked Allowed p1114e6_111e2e_1116de := by
  apply Checked.row row1114e6
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114e6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1114e6 5 64 (.sib 4 none 0 .none) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1114eb_111e2e_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1114e6_111e7a_1116de : Checked Allowed p1114e6_111e7a_1116de := by
  apply Checked.row row1114e6
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x1114e6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1114e6 5 64 (.sib 4 none 0 .none) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1114eb_111e7a_1116de, ⟨points026,List.mem_of_getElem? (i := 26) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage025 : ∀ pt ∈ points025, Checked Allowed pt := by
  simp only [points025, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1114cd_111d1c_1115e6, checked_p1114cd_111d69_1115e6, checked_p1114cd_111e2e_1116de, checked_p1114cd_111e7a_1116de, checked_p1114d0_111d1c_1115e6, checked_p1114d0_111d69_1115e6, checked_p1114d0_111e2e_1116de, checked_p1114d0_111e7a_1116de, checked_p1114d3_111d1c_1115e6, checked_p1114d3_111d69_1115e6, checked_p1114d3_111e2e_1116de, checked_p1114d3_111e7a_1116de, checked_p1114d7_111d1c_1115e6, checked_p1114d7_111d69_1115e6, checked_p1114d7_111e2e_1116de, checked_p1114d7_111e7a_1116de, checked_p1114db_111d1c_1115e6, checked_p1114db_111d69_1115e6, checked_p1114db_111e2e_1116de, checked_p1114db_111e7a_1116de, checked_p1114de_111d1c_1115e6, checked_p1114de_111d69_1115e6, checked_p1114de_111e2e_1116de, checked_p1114de_111e7a_1116de, checked_p1114e3_111d1c_1115e6, checked_p1114e3_111d69_1115e6, checked_p1114e3_111e2e_1116de, checked_p1114e3_111e7a_1116de, checked_p1114e6_111d1c_1115e6, checked_p1114e6_111d69_1115e6, checked_p1114e6_111e2e_1116de, checked_p1114e6_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
