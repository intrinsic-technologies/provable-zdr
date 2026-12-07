-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page003

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111332_111d1c_1115e6 : Checked Allowed p111332_111d1c_1115e6 := by
  apply Checked.row row111332
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8R8Effect 0x111332 3 11 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111335_111d1c_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111332_111d69_1115e6 : Checked Allowed p111332_111d69_1115e6 := by
  apply Checked.row row111332
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8R8Effect 0x111332 3 11 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111335_111d69_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111332_111e2e_1116de : Checked Allowed p111332_111e2e_1116de := by
  apply Checked.row row111332
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8R8Effect 0x111332 3 11 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111335_111e2e_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111332_111e7a_1116de : Checked Allowed p111332_111e7a_1116de := by
  apply Checked.row row111332
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8R8Effect 0x111332 3 11 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111335_111e7a_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111335_111d1c_1115e6 : Checked Allowed p111335_111d1c_1115e6 := by
  apply Checked.row row111335
  ·
    apply OperandAt.region .stack 128 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111335 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,128,1⟩)).writes s (((movM8R8Effect 0x111335 5 11 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11133a_111d1c_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,128,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111335_111d69_1115e6 : Checked Allowed p111335_111d69_1115e6 := by
  apply Checked.row row111335
  ·
    apply OperandAt.region .stack 128 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111335 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,128,1⟩)).writes s (((movM8R8Effect 0x111335 5 11 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11133a_111d69_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,128,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111335_111e2e_1116de : Checked Allowed p111335_111e2e_1116de := by
  apply Checked.row row111335
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111335 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,16,1⟩)).writes s (((movM8R8Effect 0x111335 5 11 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11133a_111e2e_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,16,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111335_111e7a_1116de : Checked Allowed p111335_111e7a_1116de := by
  apply Checked.row row111335
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111335 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,16,1⟩)).writes s (((movM8R8Effect 0x111335 5 11 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11133a_111e7a_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,16,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133a_111d1c_1115e6 : Checked Allowed p11133a_111d1c_1115e6 := by
  apply Checked.row row11133a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8Imm8Effect 0x11133a 4 11 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11133e_111d1c_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133a_111d69_1115e6 : Checked Allowed p11133a_111d69_1115e6 := by
  apply Checked.row row11133a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8Imm8Effect 0x11133a 4 11 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11133e_111d69_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133a_111e2e_1116de : Checked Allowed p11133a_111e2e_1116de := by
  apply Checked.row row11133a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8Imm8Effect 0x11133a 4 11 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11133e_111e2e_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133a_111e7a_1116de : Checked Allowed p11133a_111e7a_1116de := by
  apply Checked.row row11133a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR8Imm8Effect 0x11133a 4 11 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11133e_111e7a_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133e_111d1c_1115e6 : Checked Allowed p11133e_111d1c_1115e6 := by
  apply Checked.row row11133e
  ·
    apply OperandAt.region .stack 152 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x11133e + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 152#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movR64M64Effect 0x11133e 14 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111343_111d1c_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133e_111d69_1115e6 : Checked Allowed p11133e_111d69_1115e6 := by
  apply Checked.row row11133e
  ·
    apply OperandAt.region .stack 152 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x11133e + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 152#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movR64M64Effect 0x11133e 14 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111343_111d69_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133e_111e2e_1116de : Checked Allowed p11133e_111e2e_1116de := by
  apply Checked.row row11133e
  ·
    apply OperandAt.region .stack 40 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x11133e + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 40#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movR64M64Effect 0x11133e 14 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111343_111e2e_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11133e_111e7a_1116de : Checked Allowed p11133e_111e7a_1116de := by
  apply Checked.row row11133e
  ·
    apply OperandAt.region .stack 40 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x11133e + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 40#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movR64M64Effect 0x11133e 14 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111343_111e7a_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111343_111d1c_1115e6 : Checked Allowed p111343_111d1c_1115e6 := by
  apply Checked.row row111343
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x111343 13 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111346_111d1c_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111343_111d69_1115e6 : Checked Allowed p111343_111d69_1115e6 := by
  apply Checked.row row111343
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x111343 13 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111346_111d69_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111343_111e2e_1116de : Checked Allowed p111343_111e2e_1116de := by
  apply Checked.row row111343
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x111343 13 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111346_111e2e_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111343_111e7a_1116de : Checked Allowed p111343_111e7a_1116de := by
  apply Checked.row row111343
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x111343 13 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111346_111e7a_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111346_111d1c_1115e6 : Checked Allowed p111346_111d1c_1115e6 := by
  apply Checked.row row111346
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x111346 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111349_111d1c_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111346_111d69_1115e6 : Checked Allowed p111346_111d69_1115e6 := by
  apply Checked.row row111346
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x111346 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111349_111d69_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111346_111e2e_1116de : Checked Allowed p111346_111e2e_1116de := by
  apply Checked.row row111346
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x111346 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111349_111e2e_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111346_111e7a_1116de : Checked Allowed p111346_111e7a_1116de := by
  apply Checked.row row111346
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x111346 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111349_111e7a_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111349_111d1c_1115e6 : Checked Allowed p111349_111d1c_1115e6 := by
  apply Checked.row row111349
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR32Imm32Effect 0x111349 5 5 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11134e_111d1c_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111349_111d69_1115e6 : Checked Allowed p111349_111d69_1115e6 := by
  apply Checked.row row111349
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR32Imm32Effect 0x111349 5 5 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11134e_111d69_1115e6, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111349_111e2e_1116de : Checked Allowed p111349_111e2e_1116de := by
  apply Checked.row row111349
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR32Imm32Effect 0x111349 5 5 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11134e_111e2e_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111349_111e7a_1116de : Checked Allowed p111349_111e7a_1116de := by
  apply Checked.row row111349
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR32Imm32Effect 0x111349 5 5 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11134e_111e7a_1116de, ⟨points010,List.mem_of_getElem? (i := 10) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11134e_111d1c_1115e6 : Checked Allowed p11134e_111d1c_1115e6 := by
  apply Checked.row row11134e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11134e 5 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p111351_111d1c_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11134e_111d69_1115e6 : Checked Allowed p11134e_111d69_1115e6 := by
  apply Checked.row row11134e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11134e 5 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p111351_111d69_1115e6, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11134e_111e2e_1116de : Checked Allowed p11134e_111e2e_1116de := by
  apply Checked.row row11134e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11134e 5 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p111351_111e2e_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11134e_111e7a_1116de : Checked Allowed p11134e_111e7a_1116de := by
  apply Checked.row row11134e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((atFlags StatusFlags.CF (sbbR64R64Effect 0x11134e 5 15)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p111351_111e7a_1116de, ⟨points011,List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage010 : ∀ pt ∈ points010, Checked Allowed pt := by
  simp only [points010, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111332_111d1c_1115e6, checked_p111332_111d69_1115e6, checked_p111332_111e2e_1116de, checked_p111332_111e7a_1116de, checked_p111335_111d1c_1115e6, checked_p111335_111d69_1115e6, checked_p111335_111e2e_1116de, checked_p111335_111e7a_1116de, checked_p11133a_111d1c_1115e6, checked_p11133a_111d69_1115e6, checked_p11133a_111e2e_1116de, checked_p11133a_111e7a_1116de, checked_p11133e_111d1c_1115e6, checked_p11133e_111d69_1115e6, checked_p11133e_111e2e_1116de, checked_p11133e_111e7a_1116de, checked_p111343_111d1c_1115e6, checked_p111343_111d69_1115e6, checked_p111343_111e2e_1116de, checked_p111343_111e7a_1116de, checked_p111346_111d1c_1115e6, checked_p111346_111d69_1115e6, checked_p111346_111e2e_1116de, checked_p111346_111e7a_1116de, checked_p111349_111d1c_1115e6, checked_p111349_111d69_1115e6, checked_p111349_111e2e_1116de, checked_p111349_111e7a_1116de, checked_p11134e_111d1c_1115e6, checked_p11134e_111d69_1115e6, checked_p11134e_111e2e_1116de, checked_p11134e_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
