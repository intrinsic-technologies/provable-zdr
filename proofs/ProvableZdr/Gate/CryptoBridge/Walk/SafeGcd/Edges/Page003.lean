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
theorem checked_p111268_111d1c_1115e6 : Checked Allowed p111268_111d1c_1115e6 := by
  apply Checked.row row111268
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x111268 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126b_111d1c_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111268_111d69_1115e6 : Checked Allowed p111268_111d69_1115e6 := by
  apply Checked.row row111268
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x111268 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126b_111d69_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111268_111e2e_1116de : Checked Allowed p111268_111e2e_1116de := by
  apply Checked.row row111268
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x111268 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126b_111e2e_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111268_111e7a_1116de : Checked Allowed p111268_111e7a_1116de := by
  apply Checked.row row111268
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x111268 0 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126b_111e7a_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126b_111d1c_1115e6 : Checked Allowed p11126b_111d1c_1115e6 := by
  apply Checked.row row11126b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11126b 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126e_111d1c_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126b_111d69_1115e6 : Checked Allowed p11126b_111d69_1115e6 := by
  apply Checked.row row11126b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11126b 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126e_111d69_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126b_111e2e_1116de : Checked Allowed p11126b_111e2e_1116de := by
  apply Checked.row row11126b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11126b 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126e_111e2e_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126b_111e7a_1116de : Checked Allowed p11126b_111e7a_1116de := by
  apply Checked.row row11126b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11126b 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11126e_111e7a_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126e_111d1c_1115e6 : Checked Allowed p11126e_111d1c_1115e6 := by
  apply Checked.row row11126e
  ·
    apply OperandAt.region .stack 400 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x11126e + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 400#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x11126e 3 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p111271_111d1c_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126e_111d69_1115e6 : Checked Allowed p11126e_111d69_1115e6 := by
  apply Checked.row row11126e
  ·
    apply OperandAt.region .stack 400 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x11126e + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 400#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 400#64 := old ((.reg 6),(.relative .stack 400)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x11126e 3 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p111271_111d69_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126e_111e2e_1116de : Checked Allowed p11126e_111e2e_1116de := by
  apply Checked.row row11126e
  ·
    apply OperandAt.region .stack 488 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x11126e + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 488#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x11126e 3 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p111271_111e2e_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11126e_111e7a_1116de : Checked Allowed p11126e_111e7a_1116de := by
  apply Checked.row row11126e
  ·
    apply OperandAt.region .stack 488 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x11126e + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 488#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x11126e 3 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨p111271_111e7a_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111271_111d1c_1115e6 : Checked Allowed p111271_111d1c_1115e6 := by
  apply Checked.row row111271
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x111271 10 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111274_111d1c_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111271_111d69_1115e6 : Checked Allowed p111271_111d69_1115e6 := by
  apply Checked.row row111271
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x111271 10 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111274_111d69_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111271_111e2e_1116de : Checked Allowed p111271_111e2e_1116de := by
  apply Checked.row row111271
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x111271 10 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111274_111e2e_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111271_111e7a_1116de : Checked Allowed p111271_111e7a_1116de := by
  apply Checked.row row111271
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x111271 10 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111274_111e7a_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111274_111d1c_1115e6 : Checked Allowed p111274_111d1c_1115e6 := by
  apply Checked.row row111274
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR64R64Effect 0x111274 14 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111277_111d1c_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111274_111d69_1115e6 : Checked Allowed p111274_111d69_1115e6 := by
  apply Checked.row row111274
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR64R64Effect 0x111274 14 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111277_111d69_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111274_111e2e_1116de : Checked Allowed p111274_111e2e_1116de := by
  apply Checked.row row111274
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR64R64Effect 0x111274 14 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111277_111e2e_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111274_111e7a_1116de : Checked Allowed p111274_111e7a_1116de := by
  apply Checked.row row111274
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR64R64Effect 0x111274 14 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111277_111e7a_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111277_111d1c_1115e6 : Checked Allowed p111277_111d1c_1115e6 := by
  apply Checked.row row111277
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x111277 1 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127a_111d1c_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111277_111d69_1115e6 : Checked Allowed p111277_111d69_1115e6 := by
  apply Checked.row row111277
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x111277 1 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127a_111d69_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111277_111e2e_1116de : Checked Allowed p111277_111e2e_1116de := by
  apply Checked.row row111277
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x111277 1 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127a_111e2e_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111277_111e7a_1116de : Checked Allowed p111277_111e7a_1116de := by
  apply Checked.row row111277
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x111277 1 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127a_111e7a_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127a_111d1c_1115e6 : Checked Allowed p11127a_111d1c_1115e6 := by
  apply Checked.row row11127a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((negR64Effect 0x11127a 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127d_111d1c_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127a_111d69_1115e6 : Checked Allowed p11127a_111d69_1115e6 := by
  apply Checked.row row11127a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((negR64Effect 0x11127a 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127d_111d69_1115e6, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127a_111e2e_1116de : Checked Allowed p11127a_111e2e_1116de := by
  apply Checked.row row11127a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((negR64Effect 0x11127a 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127d_111e2e_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127a_111e7a_1116de : Checked Allowed p11127a_111e7a_1116de := by
  apply Checked.row row11127a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((negR64Effect 0x11127a 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11127d_111e7a_1116de, ⟨points003,List.mem_of_getElem? (i := 3) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127d_111d1c_1115e6 : Checked Allowed p11127d_111d1c_1115e6 := by
  apply Checked.row row11127d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11127d 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111280_111d1c_1115e6, ⟨points004,List.mem_of_getElem? (i := 4) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127d_111d69_1115e6 : Checked Allowed p11127d_111d69_1115e6 := by
  apply Checked.row row11127d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11127d 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111280_111d69_1115e6, ⟨points004,List.mem_of_getElem? (i := 4) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127d_111e2e_1116de : Checked Allowed p11127d_111e2e_1116de := by
  apply Checked.row row11127d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11127d 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111280_111e2e_1116de, ⟨points004,List.mem_of_getElem? (i := 4) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11127d_111e7a_1116de : Checked Allowed p11127d_111e7a_1116de := by
  apply Checked.row row11127d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x11127d 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111280_111e7a_1116de, ⟨points004,List.mem_of_getElem? (i := 4) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage003 : ∀ pt ∈ points003, Checked Allowed pt := by
  simp only [points003, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111268_111d1c_1115e6, checked_p111268_111d69_1115e6, checked_p111268_111e2e_1116de, checked_p111268_111e7a_1116de, checked_p11126b_111d1c_1115e6, checked_p11126b_111d69_1115e6, checked_p11126b_111e2e_1116de, checked_p11126b_111e7a_1116de, checked_p11126e_111d1c_1115e6, checked_p11126e_111d69_1115e6, checked_p11126e_111e2e_1116de, checked_p11126e_111e7a_1116de, checked_p111271_111d1c_1115e6, checked_p111271_111d69_1115e6, checked_p111271_111e2e_1116de, checked_p111271_111e7a_1116de, checked_p111274_111d1c_1115e6, checked_p111274_111d69_1115e6, checked_p111274_111e2e_1116de, checked_p111274_111e7a_1116de, checked_p111277_111d1c_1115e6, checked_p111277_111d69_1115e6, checked_p111277_111e2e_1116de, checked_p111277_111e7a_1116de, checked_p11127a_111d1c_1115e6, checked_p11127a_111d69_1115e6, checked_p11127a_111e2e_1116de, checked_p11127a_111e7a_1116de, checked_p11127d_111d1c_1115e6, checked_p11127d_111d69_1115e6, checked_p11127d_111e2e_1116de, checked_p11127d_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
