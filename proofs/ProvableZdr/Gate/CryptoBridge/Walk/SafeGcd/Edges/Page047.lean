-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page019
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page020

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1118b8_111e2e : Checked Allowed p1118b8_111e2e := by
  apply Checked.row row1118b8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118b8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118b8 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118bd_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118b8_111e7a : Checked Allowed p1118b8_111e7a := by
  apply Checked.row row1118b8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118b8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118b8 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118bd_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118bd_111e2e : Checked Allowed p1118bd_111e2e := by
  apply Checked.row row1118bd
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118bd + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movzxR32M8Effect 0x1118bd 6 15 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1118c3_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118bd_111e7a : Checked Allowed p1118bd_111e7a := by
  apply Checked.row row1118bd
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118bd + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movzxR32M8Effect 0x1118bd 6 15 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p1118c3_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118c3_111e2e : Checked Allowed p1118c3_111e2e := by
  apply Checked.row row1118c3
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118c3 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118c3 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118c8_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118c3_111e7a : Checked Allowed p1118c3_111e7a := by
  apply Checked.row row1118c3
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118c3 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118c3 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118c8_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118c8_111e2e : Checked Allowed p1118c8_111e2e := by
  apply Checked.row row1118c8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118c8 + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movzxR32M8Effect 0x1118c8 6 14 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p1118ce_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118c8_111e7a : Checked Allowed p1118c8_111e7a := by
  apply Checked.row row1118c8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118c8 + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movzxR32M8Effect 0x1118c8 6 14 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p1118ce_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118ce_111e2e : Checked Allowed p1118ce_111e2e := by
  apply Checked.row row1118ce
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118ce + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118ce 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118d3_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118ce_111e7a : Checked Allowed p1118ce_111e7a := by
  apply Checked.row row1118ce
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118ce + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118ce 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118d3_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118d3_111e2e : Checked Allowed p1118d3_111e2e := by
  apply Checked.row row1118d3
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118d3 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [7] none).writes s (((movzxR32M8Effect 0x1118d3 5 7 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p1118d8_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118d3_111e7a : Checked Allowed p1118d3_111e7a := by
  apply Checked.row row1118d3
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118d3 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [7] none).writes s (((movzxR32M8Effect 0x1118d3 5 7 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p1118d8_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118d8_111e2e : Checked Allowed p1118d8_111e2e := by
  apply Checked.row row1118d8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118d8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118d8 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118dd_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118d8_111e7a : Checked Allowed p1118d8_111e7a := by
  apply Checked.row row1118d8
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x1118d8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((atFlags (condHolds 5) (setccM8Effect 0x1118d8 5 (.sib 4 none 0 (.d8 0x10)))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118dd_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118dd_111e2e : Checked Allowed p1118dd_111e2e := by
  apply Checked.row row1118dd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((leaR64Effect 0x1118dd 9 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1118e2_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118dd_111e7a : Checked Allowed p1118dd_111e7a := by
  apply Checked.row row1118dd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((leaR64Effect 0x1118dd 9 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1118e2_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118e2_111e2e : Checked Allowed p1118e2_111e2e := by
  apply Checked.row row1118e2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((atFlags (condHolds 5) (setccR8Effect 0x1118e2 4 9)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1118e6_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118e2_111e7a : Checked Allowed p1118e2_111e7a := by
  apply Checked.row row1118e2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((atFlags (condHolds 5) (setccR8Effect 0x1118e2 4 9)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1118e6_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118e6_111e2e : Checked Allowed p1118e6_111e2e := by
  apply Checked.row row1118e6
  ·
    apply OperandAt.region .stack 188 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x44)) (0x1118e6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 188#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1118e6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1118eb_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118e6_111e7a : Checked Allowed p1118e6_111e7a := by
  apply Checked.row row1118e6
  ·
    apply OperandAt.region .stack 188 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x44)) (0x1118e6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 188#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1118e6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1118eb_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118eb_111e2e : Checked Allowed p1118eb_111e2e := by
  apply Checked.row row1118eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1118eb 6 3 ((0x248 : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 3 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p111b39_111e2e, ⟨points058,List.mem_of_getElem? (i := 58) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p1118f1_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118eb_111e7a : Checked Allowed p1118eb_111e7a := by
  apply Checked.row row1118eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1118eb 6 3 ((0x248 : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 3 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p111b39_111e7a, ⟨points058,List.mem_of_getElem? (i := 58) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p1118f1_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118f1_111e2e : Checked Allowed p1118f1_111e2e := by
  apply Checked.row row1118f1
  ·
    apply OperandAt.region .stack 134 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 14#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xe)) (0x1118f1 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 134#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 14#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,134,1⟩)).writes s (((movM8R8Effect 0x1118f1 5 9 (.sib 4 none 0 (.d8 0xe))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118f6_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,134,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118f1_111e7a : Checked Allowed p1118f1_111e7a := by
  apply Checked.row row1118f1
  ·
    apply OperandAt.region .stack 134 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 14#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xe)) (0x1118f1 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 134#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 14#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,134,1⟩)).writes s (((movM8R8Effect 0x1118f1 5 9 (.sib 4 none 0 (.d8 0xe))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1118f6_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,134,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118f6_111e2e : Checked Allowed p1118f6_111e2e := by
  apply Checked.row row1118f6
  ·
    apply OperandAt.region .stack 188 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x44)) (0x1118f6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 188#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1118f6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1118fb_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118f6_111e7a : Checked Allowed p1118f6_111e7a := by
  apply Checked.row row1118f6
  ·
    apply OperandAt.region .stack 188 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x44)) (0x1118f6 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 188#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] none).writes s (((cmpMImm8Effect 0x1118f6 5 32 (.sib 4 none 0 (.d8 0x44)) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1118fb_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118fb_111e2e : Checked Allowed p1118fb_111e2e := by
  apply Checked.row row1118fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1118fb 6 4 ((0x250 : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 4 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p111b51_111e2e, ⟨points058,List.mem_of_getElem? (i := 58) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p111901_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1118fb_111e7a : Checked Allowed p1118fb_111e7a := by
  apply Checked.row row1118fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1118fb 6 4 ((0x250 : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 4 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p111b51_111e7a, ⟨points058,List.mem_of_getElem? (i := 58) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p111901_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111901_111e2e : Checked Allowed p111901_111e2e := by
  apply Checked.row row111901
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((xorR64R64Effect 0x111901 10 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111904_111e2e, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111901_111e7a : Checked Allowed p111901_111e7a := by
  apply Checked.row row111901
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((xorR64R64Effect 0x111901 10 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111904_111e7a, ⟨points047,List.mem_of_getElem? (i := 47) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111904_111e2e : Checked Allowed p111904_111e2e := by
  apply Checked.row row111904
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((negR64Effect 0x111904 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111907_111e2e, ⟨points048,List.mem_of_getElem? (i := 48) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111904_111e7a : Checked Allowed p111904_111e7a := by
  apply Checked.row row111904
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((negR64Effect 0x111904 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111907_111e7a, ⟨points048,List.mem_of_getElem? (i := 48) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage047 : ∀ pt ∈ points047, Checked Allowed pt := by
  simp only [points047, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1118b8_111e2e, checked_p1118b8_111e7a, checked_p1118bd_111e2e, checked_p1118bd_111e7a, checked_p1118c3_111e2e, checked_p1118c3_111e7a, checked_p1118c8_111e2e, checked_p1118c8_111e7a, checked_p1118ce_111e2e, checked_p1118ce_111e7a, checked_p1118d3_111e2e, checked_p1118d3_111e7a, checked_p1118d8_111e2e, checked_p1118d8_111e7a, checked_p1118dd_111e2e, checked_p1118dd_111e7a, checked_p1118e2_111e2e, checked_p1118e2_111e7a, checked_p1118e6_111e2e, checked_p1118e6_111e7a, checked_p1118eb_111e2e, checked_p1118eb_111e7a, checked_p1118f1_111e2e, checked_p1118f1_111e7a, checked_p1118f6_111e2e, checked_p1118f6_111e7a, checked_p1118fb_111e2e, checked_p1118fb_111e7a, checked_p111901_111e2e, checked_p111901_111e7a, checked_p111904_111e2e, checked_p111904_111e7a⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
