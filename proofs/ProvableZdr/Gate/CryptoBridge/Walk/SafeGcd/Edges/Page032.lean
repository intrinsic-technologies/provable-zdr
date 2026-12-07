-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page010

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p11158f_111d1c_1115e6 : Checked Allowed p11158f_111d1c_1115e6 := by
  apply Checked.row row11158f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((xorR64R64Effect 0x11158f 10 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111592_111d1c_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11158f_111d69_1115e6 : Checked Allowed p11158f_111d69_1115e6 := by
  apply Checked.row row11158f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((xorR64R64Effect 0x11158f 10 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111592_111d69_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11158f_111e2e_1116de : Checked Allowed p11158f_111e2e_1116de := by
  apply Checked.row row11158f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((xorR64R64Effect 0x11158f 10 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111592_111e2e_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11158f_111e7a_1116de : Checked Allowed p11158f_111e7a_1116de := by
  apply Checked.row row11158f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((xorR64R64Effect 0x11158f 10 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111592_111e7a_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111592_111d1c_1115e6 : Checked Allowed p111592_111d1c_1115e6 := by
  apply Checked.row row111592
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x18)) (0x111592 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR64M64Effect 0x111592 2 (.sib 4 none 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111597_111d1c_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111592_111d69_1115e6 : Checked Allowed p111592_111d69_1115e6 := by
  apply Checked.row row111592
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x18)) (0x111592 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR64M64Effect 0x111592 2 (.sib 4 none 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111597_111d69_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111592_111e2e_1116de : Checked Allowed p111592_111e2e_1116de := by
  apply Checked.row row111592
  ·
    apply OperandAt.region .stack 24 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x18)) (0x111592 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 24#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR64M64Effect 0x111592 2 (.sib 4 none 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111597_111e2e_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111592_111e7a_1116de : Checked Allowed p111592_111e7a_1116de := by
  apply Checked.row row111592
  ·
    apply OperandAt.region .stack 24 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x18)) (0x111592 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 24#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR64M64Effect 0x111592 2 (.sib 4 none 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111597_111e7a_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111597_111d1c_1115e6 : Checked Allowed p111597_111d1c_1115e6 := by
  apply Checked.row row111597
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((andR8R8Effect 0x111597 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111599_111d1c_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111597_111d69_1115e6 : Checked Allowed p111597_111d69_1115e6 := by
  apply Checked.row row111597
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((andR8R8Effect 0x111597 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111599_111d69_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111597_111e2e_1116de : Checked Allowed p111597_111e2e_1116de := by
  apply Checked.row row111597
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((andR8R8Effect 0x111597 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111599_111e2e_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111597_111e7a_1116de : Checked Allowed p111597_111e7a_1116de := by
  apply Checked.row row111597
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((andR8R8Effect 0x111597 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111599_111e7a_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111599_111d1c_1115e6 : Checked Allowed p111599_111d1c_1115e6 := by
  apply Checked.row row111599
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((xorR8Imm8Effect 0x111599 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11159c_111d1c_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111599_111d69_1115e6 : Checked Allowed p111599_111d69_1115e6 := by
  apply Checked.row row111599
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((xorR8Imm8Effect 0x111599 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11159c_111d69_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111599_111e2e_1116de : Checked Allowed p111599_111e2e_1116de := by
  apply Checked.row row111599
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((xorR8Imm8Effect 0x111599 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11159c_111e2e_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111599_111e7a_1116de : Checked Allowed p111599_111e7a_1116de := by
  apply Checked.row row111599
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((xorR8Imm8Effect 0x111599 3 1 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11159c_111e7a_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11159c_111d1c_1115e6 : Checked Allowed p11159c_111d1c_1115e6 := by
  apply Checked.row row11159c
  ·
    apply OperandAt.region .stack 144 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x11159c + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 144#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((andR8M8Effect 0x11159c 4 1 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1115a0_111d1c_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11159c_111d69_1115e6 : Checked Allowed p11159c_111d69_1115e6 := by
  apply Checked.row row11159c
  ·
    apply OperandAt.region .stack 144 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x11159c + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 144#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((andR8M8Effect 0x11159c 4 1 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1115a0_111d69_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11159c_111e2e_1116de : Checked Allowed p11159c_111e2e_1116de := by
  apply Checked.row row11159c
  ·
    apply OperandAt.region .stack 32 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x11159c + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 32#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((andR8M8Effect 0x11159c 4 1 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1115a0_111e2e_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11159c_111e7a_1116de : Checked Allowed p11159c_111e7a_1116de := by
  apply Checked.row row11159c
  ·
    apply OperandAt.region .stack 32 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x11159c + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 32#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((andR8M8Effect 0x11159c 4 1 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1115a0_111e7a_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a0_111d1c_1115e6 : Checked Allowed p1115a0_111d1c_1115e6 := by
  apply Checked.row row1115a0
  ·
    apply OperandAt.region .stack 232 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 .none) (0x1115a0 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 232#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,232,8⟩)).writes s (((movM64R64Effect 0x1115a0 6 (.base 7 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a3_111d1c_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,232,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a0_111d69_1115e6 : Checked Allowed p1115a0_111d69_1115e6 := by
  apply Checked.row row1115a0
  ·
    apply OperandAt.region .stack 232 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 .none) (0x1115a0 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 232#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,232,8⟩)).writes s (((movM64R64Effect 0x1115a0 6 (.base 7 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a3_111d69_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,232,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a0_111e2e_1116de : Checked Allowed p1115a0_111e2e_1116de := by
  apply Checked.row row1115a0
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 .none) (0x1115a0 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,8⟩)).writes s (((movM64R64Effect 0x1115a0 6 (.base 7 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a3_111e2e_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a0_111e7a_1116de : Checked Allowed p1115a0_111e7a_1116de := by
  apply Checked.row row1115a0
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 .none) (0x1115a0 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,8⟩)).writes s (((movM64R64Effect 0x1115a0 6 (.base 7 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a3_111e7a_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a3_111d1c_1115e6 : Checked Allowed p1115a3_111d1c_1115e6 := by
  apply Checked.row row1115a3
  ·
    apply OperandAt.region .stack 240 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x8)) (0x1115a3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 240#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,240,8⟩)).writes s (((movM64R64Effect 0x1115a3 0 (.base 7 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a7_111d1c_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,240,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a3_111d69_1115e6 : Checked Allowed p1115a3_111d69_1115e6 := by
  apply Checked.row row1115a3
  ·
    apply OperandAt.region .stack 240 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x8)) (0x1115a3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 240#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,240,8⟩)).writes s (((movM64R64Effect 0x1115a3 0 (.base 7 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a7_111d69_1115e6, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,240,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a3_111e2e_1116de : Checked Allowed p1115a3_111e2e_1116de := by
  apply Checked.row row1115a3
  ·
    apply OperandAt.region .stack 144 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x8)) (0x1115a3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 144#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,144,8⟩)).writes s (((movM64R64Effect 0x1115a3 0 (.base 7 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a7_111e2e_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,144,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a3_111e7a_1116de : Checked Allowed p1115a3_111e7a_1116de := by
  apply Checked.row row1115a3
  ·
    apply OperandAt.region .stack 144 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x8)) (0x1115a3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 144#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,144,8⟩)).writes s (((movM64R64Effect 0x1115a3 0 (.base 7 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115a7_111e7a_1116de, ⟨points032,List.mem_of_getElem? (i := 32) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,144,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a7_111d1c_1115e6 : Checked Allowed p1115a7_111d1c_1115e6 := by
  apply Checked.row row1115a7
  ·
    apply OperandAt.region .stack 248 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x10)) (0x1115a7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 248#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,248,8⟩)).writes s (((movM64R64Effect 0x1115a7 8 (.base 7 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115ab_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,248,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a7_111d69_1115e6 : Checked Allowed p1115a7_111d69_1115e6 := by
  apply Checked.row row1115a7
  ·
    apply OperandAt.region .stack 248 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x10)) (0x1115a7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 248#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,248,8⟩)).writes s (((movM64R64Effect 0x1115a7 8 (.base 7 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115ab_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,248,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a7_111e2e_1116de : Checked Allowed p1115a7_111e2e_1116de := by
  apply Checked.row row1115a7
  ·
    apply OperandAt.region .stack 152 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x10)) (0x1115a7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 152#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,152,8⟩)).writes s (((movM64R64Effect 0x1115a7 8 (.base 7 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115ab_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,152,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115a7_111e7a_1116de : Checked Allowed p1115a7_111e7a_1116de := by
  apply Checked.row row1115a7
  ·
    apply OperandAt.region .stack 152 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x10)) (0x1115a7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 152#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,152,8⟩)).writes s (((movM64R64Effect 0x1115a7 8 (.base 7 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115ab_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,152,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage032 : ∀ pt ∈ points032, Checked Allowed pt := by
  simp only [points032, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p11158f_111d1c_1115e6, checked_p11158f_111d69_1115e6, checked_p11158f_111e2e_1116de, checked_p11158f_111e7a_1116de, checked_p111592_111d1c_1115e6, checked_p111592_111d69_1115e6, checked_p111592_111e2e_1116de, checked_p111592_111e7a_1116de, checked_p111597_111d1c_1115e6, checked_p111597_111d69_1115e6, checked_p111597_111e2e_1116de, checked_p111597_111e7a_1116de, checked_p111599_111d1c_1115e6, checked_p111599_111d69_1115e6, checked_p111599_111e2e_1116de, checked_p111599_111e7a_1116de, checked_p11159c_111d1c_1115e6, checked_p11159c_111d69_1115e6, checked_p11159c_111e2e_1116de, checked_p11159c_111e7a_1116de, checked_p1115a0_111d1c_1115e6, checked_p1115a0_111d69_1115e6, checked_p1115a0_111e2e_1116de, checked_p1115a0_111e7a_1116de, checked_p1115a3_111d1c_1115e6, checked_p1115a3_111d69_1115e6, checked_p1115a3_111e2e_1116de, checked_p1115a3_111e7a_1116de, checked_p1115a7_111d1c_1115e6, checked_p1115a7_111d69_1115e6, checked_p1115a7_111e2e_1116de, checked_p1115a7_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
