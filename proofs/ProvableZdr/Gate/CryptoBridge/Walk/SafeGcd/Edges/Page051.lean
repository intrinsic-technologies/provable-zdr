-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page022

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111994_111e2e : Checked Allowed p111994_111e2e := by
  apply Checked.row row111994
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((orR64R64Effect 0x111994 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111997_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111994_111e7a : Checked Allowed p111994_111e7a := by
  apply Checked.row row111994
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((orR64R64Effect 0x111994 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111997_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111997_111e2e : Checked Allowed p111997_111e2e := by
  apply Checked.row row111997
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x111997 0 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11199a_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111997_111e7a : Checked Allowed p111997_111e7a := by
  apply Checked.row row111997
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x111997 0 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11199a_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11199a_111e2e : Checked Allowed p11199a_111e2e := by
  apply Checked.row row11199a
  ·
    apply OperandAt.region .stack 200 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 80#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x50)) (0x11199a + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 200#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 80#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [7] none).writes s (((movR64M64Effect 0x11199a 7 (.sib 4 none 0 (.d8 0x50))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p11199f_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11199a_111e7a : Checked Allowed p11199a_111e7a := by
  apply Checked.row row11199a
  ·
    apply OperandAt.region .stack 200 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 80#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x50)) (0x11199a + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 200#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 80#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [7] none).writes s (((movR64M64Effect 0x11199a 7 (.sib 4 none 0 (.d8 0x50))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p11199f_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11199f_111e2e : Checked Allowed p11199f_111e2e := by
  apply Checked.row row11199f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR64R64Effect 0x11199f 0 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1119a2_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11199f_111e7a : Checked Allowed p11199f_111e7a := by
  apply Checked.row row11199f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR64R64Effect 0x11199f 0 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1119a2_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119a2_111e2e : Checked Allowed p1119a2_111e2e := by
  apply Checked.row row1119a2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1119a2 1 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119a5_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119a2_111e7a : Checked Allowed p1119a2_111e7a := by
  apply Checked.row row1119a2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x1119a2 1 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119a5_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119a5_111e2e : Checked Allowed p1119a5_111e2e := by
  apply Checked.row row1119a5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((notR64Effect 0x1119a5 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119a8_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119a5_111e7a : Checked Allowed p1119a5_111e7a := by
  apply Checked.row row1119a5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((notR64Effect 0x1119a5 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119a8_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119a8_111e2e : Checked Allowed p1119a8_111e2e := by
  apply Checked.row row1119a8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x1119a8 6 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1119ab_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119a8_111e7a : Checked Allowed p1119a8_111e7a := by
  apply Checked.row row1119a8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x1119a8 6 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1119ab_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119ab_111e2e : Checked Allowed p1119ab_111e2e := by
  apply Checked.row row1119ab
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x1119ab 6 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1119ae_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119ab_111e7a : Checked Allowed p1119ab_111e7a := by
  apply Checked.row row1119ab
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x1119ab 6 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1119ae_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119ae_111e2e : Checked Allowed p1119ae_111e2e := by
  apply Checked.row row1119ae
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1119ae 1 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119b1_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119ae_111e7a : Checked Allowed p1119ae_111e7a := by
  apply Checked.row row1119ae
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1119ae 1 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119b1_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119b1_111e2e : Checked Allowed p1119b1_111e2e := by
  apply Checked.row row1119b1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x1119b1 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119b4_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119b1_111e7a : Checked Allowed p1119b1_111e7a := by
  apply Checked.row row1119b1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x1119b1 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119b4_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119b4_111e2e : Checked Allowed p1119b4_111e2e := by
  apply Checked.row row1119b4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1119b4 1 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119b7_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119b4_111e7a : Checked Allowed p1119b4_111e7a := by
  apply Checked.row row1119b4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((orR64R64Effect 0x1119b4 1 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119b7_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119b7_111e2e : Checked Allowed p1119b7_111e2e := by
  apply Checked.row row1119b7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((shrR64Effect 0x1119b7 4 1 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119bb_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119b7_111e7a : Checked Allowed p1119b7_111e7a := by
  apply Checked.row row1119b7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((shrR64Effect 0x1119b7 4 1 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119bb_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119bb_111e2e : Checked Allowed p1119bb_111e2e := by
  apply Checked.row row1119bb
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1119bb + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,8⟩)).writes s (((movM64R64Effect 0x1119bb 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1119c0_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119bb_111e7a : Checked Allowed p1119bb_111e7a := by
  apply Checked.row row1119bb
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1119bb + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,8⟩)).writes s (((movM64R64Effect 0x1119bb 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1119c0_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119c0_111e2e : Checked Allowed p1119c0_111e2e := by
  apply Checked.row row1119c0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((leaR64Effect 0x1119c0 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119c5_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119c0_111e7a : Checked Allowed p1119c0_111e7a := by
  apply Checked.row row1119c0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((leaR64Effect 0x1119c0 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1119c5_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119c5_111e2e : Checked Allowed p1119c5_111e2e := by
  apply Checked.row row1119c5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((xorR32R32Effect 0x1119c5 3 9 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1119c8_111e2e, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119c5_111e7a : Checked Allowed p1119c5_111e7a := by
  apply Checked.row row1119c5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((xorR32R32Effect 0x1119c5 3 9 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1119c8_111e7a, ⟨points051,List.mem_of_getElem? (i := 51) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119c8_111e2e : Checked Allowed p1119c8_111e2e := by
  apply Checked.row row1119c8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1119c8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((subR64M64Effect 0x1119c8 9 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1119cd_111e2e, ⟨points052,List.mem_of_getElem? (i := 52) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1119c8_111e7a : Checked Allowed p1119c8_111e7a := by
  apply Checked.row row1119c8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1119c8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((subR64M64Effect 0x1119c8 9 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1119cd_111e7a, ⟨points052,List.mem_of_getElem? (i := 52) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage051 : ∀ pt ∈ points051, Checked Allowed pt := by
  simp only [points051, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111994_111e2e, checked_p111994_111e7a, checked_p111997_111e2e, checked_p111997_111e7a, checked_p11199a_111e2e, checked_p11199a_111e7a, checked_p11199f_111e2e, checked_p11199f_111e7a, checked_p1119a2_111e2e, checked_p1119a2_111e7a, checked_p1119a5_111e2e, checked_p1119a5_111e7a, checked_p1119a8_111e2e, checked_p1119a8_111e7a, checked_p1119ab_111e2e, checked_p1119ab_111e7a, checked_p1119ae_111e2e, checked_p1119ae_111e7a, checked_p1119b1_111e2e, checked_p1119b1_111e7a, checked_p1119b4_111e2e, checked_p1119b4_111e7a, checked_p1119b7_111e2e, checked_p1119b7_111e7a, checked_p1119bb_111e2e, checked_p1119bb_111e7a, checked_p1119c0_111e2e, checked_p1119c0_111e7a, checked_p1119c5_111e2e, checked_p1119c5_111e7a, checked_p1119c8_111e2e, checked_p1119c8_111e7a⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
