-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page016

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111790_111e2e : Checked Allowed p111790_111e2e := by
  apply Checked.row row111790
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((orR64R64Effect 0x111790 6 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111793_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111790_111e7a : Checked Allowed p111790_111e7a := by
  apply Checked.row row111790
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((orR64R64Effect 0x111790 6 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111793_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111793_111e2e : Checked Allowed p111793_111e2e := by
  apply Checked.row row111793
  ·
    apply OperandAt.region .stack 176 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x38)) (0x111793 + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 176#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((movzxR32M8Effect 0x111793 6 9 (.sib 4 none 0 (.d8 0x38))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111799_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111793_111e7a : Checked Allowed p111793_111e7a := by
  apply Checked.row row111793
  ·
    apply OperandAt.region .stack 176 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x38)) (0x111793 + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 176#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 56#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((movzxR32M8Effect 0x111793 6 9 (.sib 4 none 0 (.d8 0x38))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111799_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111799_111e2e : Checked Allowed p111799_111e2e := by
  apply Checked.row row111799
  ·
    apply OperandAt.region .stack 135 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 15#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xf)) (0x111799 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 135#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 15#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,135,1⟩)).writes s (((movM8R8Effect 0x111799 5 9 (.sib 4 none 0 (.d8 0xf))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11179e_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,135,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111799_111e7a : Checked Allowed p111799_111e7a := by
  apply Checked.row row111799
  ·
    apply OperandAt.region .stack 135 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 15#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xf)) (0x111799 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 135#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 15#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,135,1⟩)).writes s (((movM8R8Effect 0x111799 5 9 (.sib 4 none 0 (.d8 0xf))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p11179e_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,135,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11179e_111e2e : Checked Allowed p11179e_111e2e := by
  apply Checked.row row11179e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((shrR64Effect 0x11179e 4 6 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1117a2_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11179e_111e7a : Checked Allowed p11179e_111e7a := by
  apply Checked.row row11179e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((shrR64Effect 0x11179e 4 6 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1117a2_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117a2_111e2e : Checked Allowed p1117a2_111e2e := by
  apply Checked.row row1117a2
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1117a2 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,8⟩)).writes s (((movM64R64Effect 0x1117a2 6 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1117a7_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117a2_111e7a : Checked Allowed p1117a2_111e7a := by
  apply Checked.row row1117a2
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1117a2 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,8⟩)).writes s (((movM64R64Effect 0x1117a2 6 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1117a7_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117a7_111e2e : Checked Allowed p1117a7_111e2e := by
  apply Checked.row row1117a7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((leaR64Effect 0x1117a7 6 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1117ac_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117a7_111e7a : Checked Allowed p1117a7_111e7a := by
  apply Checked.row row1117a7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((leaR64Effect 0x1117a7 6 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1117ac_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117ac_111e2e : Checked Allowed p1117ac_111e2e := by
  apply Checked.row row1117ac
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR32R32Effect 0x1117ac 3 12 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117af_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117ac_111e7a : Checked Allowed p1117ac_111e7a := by
  apply Checked.row row1117ac
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR32R32Effect 0x1117ac 3 12 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117af_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117af_111e2e : Checked Allowed p1117af_111e2e := by
  apply Checked.row row1117af
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1117af + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [12] none).writes s (((subR64M64Effect 0x1117af 12 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117b4_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117af_111e7a : Checked Allowed p1117af_111e7a := by
  apply Checked.row row1117af
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1117af + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [12] none).writes s (((subR64M64Effect 0x1117af 12 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117b4_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117b4_111e2e : Checked Allowed p1117b4_111e2e := by
  apply Checked.row row1117b4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x1117b4 15 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117b7_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117b4_111e7a : Checked Allowed p1117b4_111e7a := by
  apply Checked.row row1117b4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x1117b4 15 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117b7_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117b7_111e2e : Checked Allowed p1117b7_111e2e := by
  apply Checked.row row1117b7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((subR64R64Effect 0x1117b7 15 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117ba_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117b7_111e7a : Checked Allowed p1117b7_111e7a := by
  apply Checked.row row1117b7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((subR64R64Effect 0x1117b7 15 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117ba_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117ba_111e2e : Checked Allowed p1117ba_111e2e := by
  apply Checked.row row1117ba
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((sarR64Effect 0x1117ba 4 12 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117be_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117ba_111e7a : Checked Allowed p1117ba_111e7a := by
  apply Checked.row row1117ba
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((sarR64Effect 0x1117ba 4 12 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117be_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117be_111e2e : Checked Allowed p1117be_111e2e := by
  apply Checked.row row1117be
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((addR64R64Effect 0x1117be 12 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117c1_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117be_111e7a : Checked Allowed p1117be_111e7a := by
  apply Checked.row row1117be
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((addR64R64Effect 0x1117be 12 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1117c1_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117c1_111e2e : Checked Allowed p1117c1_111e2e := by
  apply Checked.row row1117c1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((notR64Effect 0x1117c1 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p1117c4_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117c1_111e7a : Checked Allowed p1117c1_111e7a := by
  apply Checked.row row1117c1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((notR64Effect 0x1117c1 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p1117c4_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117c4_111e2e : Checked Allowed p1117c4_111e2e := by
  apply Checked.row row1117c4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x1117c4 15 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117c7_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117c4_111e7a : Checked Allowed p1117c4_111e7a := by
  apply Checked.row row1117c4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x1117c4 15 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117c7_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117c7_111e2e : Checked Allowed p1117c7_111e2e := by
  apply Checked.row row1117c7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x1117c7 15 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117ca_111e2e, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117c7_111e7a : Checked Allowed p1117c7_111e7a := by
  apply Checked.row row1117c7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x1117c7 15 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1117ca_111e7a, ⟨points042,List.mem_of_getElem? (i := 42) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117ca_111e2e : Checked Allowed p1117ca_111e2e := by
  apply Checked.row row1117ca
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((orR64R64Effect 0x1117ca 8 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p1117cd_111e2e, ⟨points043,List.mem_of_getElem? (i := 43) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1117ca_111e7a : Checked Allowed p1117ca_111e7a := by
  apply Checked.row row1117ca
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((orR64R64Effect 0x1117ca 8 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p1117cd_111e7a, ⟨points043,List.mem_of_getElem? (i := 43) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage042 : ∀ pt ∈ points042, Checked Allowed pt := by
  simp only [points042, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111790_111e2e, checked_p111790_111e7a, checked_p111793_111e2e, checked_p111793_111e7a, checked_p111799_111e2e, checked_p111799_111e7a, checked_p11179e_111e2e, checked_p11179e_111e7a, checked_p1117a2_111e2e, checked_p1117a2_111e7a, checked_p1117a7_111e2e, checked_p1117a7_111e7a, checked_p1117ac_111e2e, checked_p1117ac_111e7a, checked_p1117af_111e2e, checked_p1117af_111e7a, checked_p1117b4_111e2e, checked_p1117b4_111e7a, checked_p1117b7_111e2e, checked_p1117b7_111e7a, checked_p1117ba_111e2e, checked_p1117ba_111e7a, checked_p1117be_111e2e, checked_p1117be_111e7a, checked_p1117c1_111e2e, checked_p1117c1_111e7a, checked_p1117c4_111e2e, checked_p1117c4_111e7a, checked_p1117c7_111e2e, checked_p1117c7_111e7a, checked_p1117ca_111e2e, checked_p1117ca_111e7a⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
