-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page009

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111527_111d1c_1115e6 : Checked Allowed p111527_111d1c_1115e6 := by
  apply Checked.row row111527
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((addR64R64Effect 0x111527 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11152a_111d1c_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111527_111d69_1115e6 : Checked Allowed p111527_111d69_1115e6 := by
  apply Checked.row row111527
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((addR64R64Effect 0x111527 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11152a_111d69_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111527_111e2e_1116de : Checked Allowed p111527_111e2e_1116de := by
  apply Checked.row row111527
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((addR64R64Effect 0x111527 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11152a_111e2e_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111527_111e7a_1116de : Checked Allowed p111527_111e7a_1116de := by
  apply Checked.row row111527
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((addR64R64Effect 0x111527 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11152a_111e7a_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152a_111d1c_1115e6 : Checked Allowed p11152a_111d1c_1115e6 := by
  apply Checked.row row11152a
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x11152a + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,1⟩)).writes s (((movM8R8Effect 0x11152a 3 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11152d_111d1c_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152a_111d69_1115e6 : Checked Allowed p11152a_111d69_1115e6 := by
  apply Checked.row row11152a
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x11152a + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,112,1⟩)).writes s (((movM8R8Effect 0x11152a 3 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11152d_111d69_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,112,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152a_111e2e_1116de : Checked Allowed p11152a_111e2e_1116de := by
  apply Checked.row row11152a
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x11152a + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,1⟩)).writes s (((movM8R8Effect 0x11152a 3 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11152d_111e2e_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152a_111e7a_1116de : Checked Allowed p11152a_111e7a_1116de := by
  apply Checked.row row11152a
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x11152a + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,0,1⟩)).writes s (((movM8R8Effect 0x11152a 3 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11152d_111e7a_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,0,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152d_111d1c_1115e6 : Checked Allowed p11152d_111d1c_1115e6 := by
  apply Checked.row row11152d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x11152d 15 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p111530_111d1c_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152d_111d69_1115e6 : Checked Allowed p11152d_111d69_1115e6 := by
  apply Checked.row row11152d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x11152d 15 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p111530_111d69_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152d_111e2e_1116de : Checked Allowed p11152d_111e2e_1116de := by
  apply Checked.row row11152d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x11152d 15 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p111530_111e2e_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11152d_111e7a_1116de : Checked Allowed p11152d_111e7a_1116de := by
  apply Checked.row row11152d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x11152d 15 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p111530_111e7a_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111530_111d1c_1115e6 : Checked Allowed p111530_111d1c_1115e6 := by
  apply Checked.row row111530
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR64R64Effect 0x111530 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111533_111d1c_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111530_111d69_1115e6 : Checked Allowed p111530_111d69_1115e6 := by
  apply Checked.row row111530
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR64R64Effect 0x111530 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111533_111d69_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111530_111e2e_1116de : Checked Allowed p111530_111e2e_1116de := by
  apply Checked.row row111530
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR64R64Effect 0x111530 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111533_111e2e_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111530_111e7a_1116de : Checked Allowed p111530_111e7a_1116de := by
  apply Checked.row row111530
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR64R64Effect 0x111530 12 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111533_111e7a_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111533_111d1c_1115e6 : Checked Allowed p111533_111d1c_1115e6 := by
  apply Checked.row row111533
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111533 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111533 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111537_111d1c_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111533_111d69_1115e6 : Checked Allowed p111533_111d69_1115e6 := by
  apply Checked.row row111533
  ·
    apply OperandAt.region .stack 112 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111533 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 112#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111533 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111537_111d69_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111533_111e2e_1116de : Checked Allowed p111533_111e2e_1116de := by
  apply Checked.row row111533
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111533 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111533 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111537_111e2e_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111533_111e7a_1116de : Checked Allowed p111533_111e7a_1116de := by
  apply Checked.row row111533
  ·
    apply OperandAt.region .stack 0 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111533 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 0#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movzxR32M8Effect 0x111533 4 6 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111537_111e7a_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111537_111d1c_1115e6 : Checked Allowed p111537_111d1c_1115e6 := by
  apply Checked.row row111537
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((negR64Effect 0x111537 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153a_111d1c_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111537_111d69_1115e6 : Checked Allowed p111537_111d69_1115e6 := by
  apply Checked.row row111537
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((negR64Effect 0x111537 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153a_111d69_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111537_111e2e_1116de : Checked Allowed p111537_111e2e_1116de := by
  apply Checked.row row111537
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((negR64Effect 0x111537 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153a_111e2e_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111537_111e7a_1116de : Checked Allowed p111537_111e7a_1116de := by
  apply Checked.row row111537
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((negR64Effect 0x111537 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153a_111e7a_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153a_111d1c_1115e6 : Checked Allowed p11153a_111d1c_1115e6 := by
  apply Checked.row row11153a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x11153a 6 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153d_111d1c_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153a_111d69_1115e6 : Checked Allowed p11153a_111d69_1115e6 := by
  apply Checked.row row11153a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x11153a 6 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153d_111d69_1115e6, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153a_111e2e_1116de : Checked Allowed p11153a_111e2e_1116de := by
  apply Checked.row row11153a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x11153a 6 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153d_111e2e_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153a_111e7a_1116de : Checked Allowed p11153a_111e7a_1116de := by
  apply Checked.row row11153a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x11153a 6 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11153d_111e7a_1116de, ⟨points028,List.mem_of_getElem? (i := 28) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153d_111d1c_1115e6 : Checked Allowed p11153d_111d1c_1115e6 := by
  apply Checked.row row11153d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((xorR64R64Effect 0x11153d 6 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111540_111d1c_1115e6, ⟨points029,List.mem_of_getElem? (i := 29) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153d_111d69_1115e6 : Checked Allowed p11153d_111d69_1115e6 := by
  apply Checked.row row11153d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((xorR64R64Effect 0x11153d 6 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111540_111d69_1115e6, ⟨points029,List.mem_of_getElem? (i := 29) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153d_111e2e_1116de : Checked Allowed p11153d_111e2e_1116de := by
  apply Checked.row row11153d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((xorR64R64Effect 0x11153d 6 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111540_111e2e_1116de, ⟨points029,List.mem_of_getElem? (i := 29) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11153d_111e7a_1116de : Checked Allowed p11153d_111e7a_1116de := by
  apply Checked.row row11153d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((xorR64R64Effect 0x11153d 6 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111540_111e7a_1116de, ⟨points029,List.mem_of_getElem? (i := 29) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage028 : ∀ pt ∈ points028, Checked Allowed pt := by
  simp only [points028, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111527_111d1c_1115e6, checked_p111527_111d69_1115e6, checked_p111527_111e2e_1116de, checked_p111527_111e7a_1116de, checked_p11152a_111d1c_1115e6, checked_p11152a_111d69_1115e6, checked_p11152a_111e2e_1116de, checked_p11152a_111e7a_1116de, checked_p11152d_111d1c_1115e6, checked_p11152d_111d69_1115e6, checked_p11152d_111e2e_1116de, checked_p11152d_111e7a_1116de, checked_p111530_111d1c_1115e6, checked_p111530_111d69_1115e6, checked_p111530_111e2e_1116de, checked_p111530_111e7a_1116de, checked_p111533_111d1c_1115e6, checked_p111533_111d69_1115e6, checked_p111533_111e2e_1116de, checked_p111533_111e7a_1116de, checked_p111537_111d1c_1115e6, checked_p111537_111d69_1115e6, checked_p111537_111e2e_1116de, checked_p111537_111e7a_1116de, checked_p11153a_111d1c_1115e6, checked_p11153a_111d69_1115e6, checked_p11153a_111e2e_1116de, checked_p11153a_111e7a_1116de, checked_p11153d_111d1c_1115e6, checked_p11153d_111d69_1115e6, checked_p11153d_111e2e_1116de, checked_p11153d_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
