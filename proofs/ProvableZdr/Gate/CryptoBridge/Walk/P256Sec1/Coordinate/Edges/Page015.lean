-- Generated from the linked coordinate Montgomery multiplier.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Rows.Page015

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

theorem checked_p109479 : Checked p109479 p10947c := by
  apply Checked.row row109479
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((testR64R64Effect 0x109479 15 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10947c : Checked p10947c p109480 := by
  apply Checked.row row10947c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((atFlags (condHolds 4) (setccR8Effect 0x10947c 4 5)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109480 : Checked p109480 p109483 := by
  apply Checked.row row109480
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((andR8R8Effect 0x109480 3 5 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109483 : Checked p109483 p109488 := by
  apply Checked.row row109483
  ·
    apply OperandAt.region .stack 8 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x109483 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 8#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,8,1⟩)).writes s (((movM8R8Effect 0x109483 5 5 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,8,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109488 : Checked p109488 p10948d := by
  apply Checked.row row109488
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((leaR64Effect 0x109488 15 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10948d : Checked p10948d p109493 := by
  apply Checked.row row10948d
  ·
    apply OperandAt.region .stack 8 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x10948d + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 8#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movzxR32M8Effect 0x10948d 6 15 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109493 : Checked p109493 p109496 := by
  apply Checked.row row109493
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((decR64Effect 0x109493 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109496 : Checked p109496 p109499 := by
  apply Checked.row row109496
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x109496 15 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109499 : Checked p109499 p10949d := by
  apply Checked.row row109499
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((sarR64Effect 0x109499 4 15 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10949d : Checked p10949d p1094a2 := by
  apply Checked.row row10949d
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x10949d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,16,1⟩)).writes s (((addM8Imm8Effect 0x10949d 5 (.sib 4 none 0 (.d8 0x10)) 0xff) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,16,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094a2 : Checked p1094a2 p1094a5 := by
  apply Checked.row row1094a2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1094a2 15 10)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094a5 : Checked p1094a5 p1094a9 := by
  apply Checked.row row1094a5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((shrR64Effect 0x1094a5 4 15 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094a9 : Checked p1094a9 p1094ae := by
  apply Checked.row row1094a9
  ·
    apply OperandAt.region .stack 8 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x1094a9 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 8#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,8,8⟩)).writes s (((movM64R64Effect 0x1094a9 15 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,8,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094ae : Checked p1094ae p1094b3 := by
  apply Checked.row row1094ae
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((leaR64Effect 0x1094ae 10 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094b3 : Checked p1094b3 p1094b8 := by
  apply Checked.row row1094b3
  ·
    apply OperandAt.region .stack 8 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x1094b3 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 8#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,8,1⟩)).writes s (((movM8R8Effect 0x1094b3 5 5 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,8,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094b8 : Checked p1094b8 p1094be := by
  apply Checked.row row1094b8
  ·
    apply OperandAt.region .stack 8 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x1094b8 + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 8#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [10] none).writes s (((movzxR32M8Effect 0x1094b8 6 10 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094be : Checked p1094be p1094c1 := by
  apply Checked.row row1094be
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((xorR64R64Effect 0x1094be 1 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094c1 : Checked p1094c1 p1094c4 := by
  apply Checked.row row1094c1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((negR64Effect 0x1094c1 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094c4 : Checked p1094c4 p1094c7 := by
  apply Checked.row row1094c4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((andR64R64Effect 0x1094c4 10 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094c7 : Checked p1094c7 p1094ca := by
  apply Checked.row row1094c7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((xorR64R64Effect 0x1094c7 10 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094ca : Checked p1094ca p1094cf := by
  apply Checked.row row1094ca
  ·
    apply OperandAt.region .stack 8 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x1094ca + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 8#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,8,1⟩)).writes s (((movM8R8Effect 0x1094ca 5 5 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,8,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094cf : Checked p1094cf p1094d4 := by
  apply Checked.row row1094cf
  ·
    apply OperandAt.region .stack 8 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x1094cf + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 8#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x1094cf 5 1 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094d4 : Checked p1094d4 p1094d7 := by
  apply Checked.row row1094d4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((xorR64R64Effect 0x1094d4 6 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1094d7 : Checked p1094d7 p1094da := by
  apply Checked.row row1094d7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((negR64Effect 0x1094d7 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem block015 : Block 24 p109479 p1094da :=
  .cons checked_p109479 ( .cons checked_p10947c ( .cons checked_p109480 ( .cons checked_p109483 ( .cons checked_p109488 ( .cons checked_p10948d ( .cons checked_p109493 ( .cons checked_p109496 ( .cons checked_p109499 ( .cons checked_p10949d ( .cons checked_p1094a2 ( .cons checked_p1094a5 ( .cons checked_p1094a9 ( .cons checked_p1094ae ( .cons checked_p1094b3 ( .cons checked_p1094b8 ( .cons checked_p1094be ( .cons checked_p1094c1 ( .cons checked_p1094c4 ( .cons checked_p1094c7 ( .cons checked_p1094ca ( .cons checked_p1094cf ( .cons checked_p1094d4 ( .cons checked_p1094d7 (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
