-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page039
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page040
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page041

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1120ef : Checked Allowed p1120ef := by
  apply Checked.row row1120ef
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x1120ef 6 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1120f2, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1120f2 : Checked Allowed p1120f2 := by
  apply Checked.row row1120f2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((addR64R64Effect 0x1120f2 12 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p1120f5, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1120f5 : Checked Allowed p1120f5 := by
  apply Checked.row row1120f5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((movR64R64Effect 0x1120f5 7 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p1120f8, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1120f8 : Checked Allowed p1120f8 := by
  apply Checked.row row1120f8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x1120f8 6 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p1120fb, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1120fb : Checked Allowed p1120fb := by
  apply Checked.row row1120fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((decR32Effect 0x1120fb 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p1120fd, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1120fd : Checked Allowed p1120fd := by
  apply Checked.row row1120fd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1120fd 6 5 ((0xfffffebd : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 5 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p111fc0, ⟨points065,List.mem_of_getElem? (i := 65) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p112103, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112103 : Checked Allowed p112103 := by
  apply Checked.row row112103
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((fun _ => jmpEffect 0x112103 5 ((0xfffffbc9 : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p111cd1, ⟨points060,List.mem_of_getElem? (i := 60) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112108 : Checked Allowed p112108 := by
  apply Checked.row row112108
  ·
    apply OperandAt.region .stack 592 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 280#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x118)) (0x112108 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 592#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 280#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x112108 0 (.sib 4 none 0 (.d32 0x118))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112110, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112110 : Checked Allowed p112110 := by
  apply Checked.row row112110
  ·
    apply OperandAt.region .stack 576 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 264#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x108)) (0x112110 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 576#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 264#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((orR64M64Effect 0x112110 0 (.sib 4 none 0 (.d32 0x108))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112118, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112118 : Checked Allowed p112118 := by
  apply Checked.row row112118
  ·
    apply OperandAt.region .stack 568 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 256#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x100)) (0x112118 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 568#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 256#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((orR64M64Effect 0x112118 0 (.sib 4 none 0 (.d32 0x100))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112120, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112120 : Checked Allowed p112120 := by
  apply Checked.row row112120
  ·
    apply OperandAt.region .stack 584 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 272#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x110)) (0x112120 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 584#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 272#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((orR64M64Effect 0x112120 0 (.sib 4 none 0 (.d32 0x110))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112128, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112128 : Checked Allowed p112128 := by
  apply Checked.row row112128
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((atFlags (condHolds 5) (setccR8Effect 0x112128 3 3)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p11212b, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11212b : Checked Allowed p11212b := by
  apply Checked.row row11212b
  ·
    apply OperandAt.region .stack 432 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 120#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x78)) (0x11212b + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 432#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 120#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR32M32LowEffect 0x11212b 2 (.sib 4 none 0 (.d8 0x78))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11212f, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11212f : Checked Allowed p11212f := by
  apply Checked.row row11212f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((leaR64Effect 0x11212f 6 (.sib 4 none 0 (.d32 0xb0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p112137, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 6),(.relative .stack 488))]) (c := (Changes.mk [6] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64
        have upd : (t.GPR[gprIndex 6] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 176#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112137 : Checked Allowed p112137 := by
  apply Checked.row row112137
  ·
    apply OperandAt.region .stack 600 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 288#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x120)) (0x112137 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 600#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 288#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movR64M64Effect 0x112137 14 (.sib 4 none 0 (.d32 0x120))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p11213f, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 14),(.relative .output 0))]) (c := (Changes.mk [14] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 14] : BitVec 64) = Area.output.base s + 0#64
        have upd : (t.GPR[gprIndex 14] : BitVec 64) = memLoad r.external (((.operand (.sib 4 none 0 (.d32 0x120)) (0x112137 + BitVec.ofNat 64 8)) : Address).eval r) 64 := held.writes
        rw [loc] at upd
        have w600 : memLoad r.external (Area.stack.base s + 600#64) 64 = Area.output.base s + 0#64 := old ((.slot 600),(.relative .output 0)) (by decide)
        exact upd.trans w600
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11213f : Checked Allowed p11213f := by
  apply Checked.row row11213f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((movR64R64Effect 0x11213f 7 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p112142, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 7),(.relative .output 0))]) (c := (Changes.mk [7] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64
        have vr14 : (r.GPR[gprIndex 14] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 14),(.relative .output 0)) (by decide)
        exact Eq.trans (show (t.GPR[gprIndex 7] : BitVec 64) = (r.GPR[gprIndex 14] : BitVec 64) from held.writes) vr14
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112142 : Checked Allowed p112142 := by
  apply Checked.row row112142
  ·
    apply OperandAt.region .stack 440 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 128#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x80)) (0x112142 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 440#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 128#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x112142 1 (.sib 4 none 0 (.d32 0x80))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11214a, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 1),(.relative .modulus 0))]) (c := (Changes.mk [1] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64
        have upd : (t.GPR[gprIndex 1] : BitVec 64) = memLoad r.external (((.operand (.sib 4 none 0 (.d32 0x80)) (0x112142 + BitVec.ofNat 64 8)) : Address).eval r) 64 := held.writes
        rw [loc] at upd
        have w440 : memLoad r.external (Area.stack.base s + 440#64) 64 = Area.modulus.base s + 0#64 := old ((.slot 440),(.relative .modulus 0)) (by decide)
        exact upd.trans w440
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11214a : Checked Allowed p11214a := by
  apply Checked.row row11214a
  ·
    apply OperandAt.region .stack 304 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 304#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,304,8⟩)).writes s (((callEffect (fun _ => 0x1126c0) 0x11214f) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1126c0_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 304),(.literal 0x11214f)),((.reg 4),(.relative .stack 304))]) (c := (Changes.mk [4] (some ⟨.stack,304,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 304#64) 64 = 0x11214f
          have upd : memLoad t.external ((.push : Address).eval r) 64 = 0x11214f := held.writes.2
          rw [loc] at upd
          exact upd
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11214f : Checked Allowed p11214f := by
  apply Checked.row row11214f
  ·
    apply OperandAt.region .stack 400 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 88#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x58)) (0x11214f + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 400#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 88#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x11214f 0 (.sib 4 none 0 (.d8 0x58))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112154, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112154 : Checked Allowed p112154 := by
  apply Checked.row row112154
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((xorR64Imm8Effect 0x112154 0 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112158, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112158 : Checked Allowed p112158 := by
  apply Checked.row row112158
  ·
    apply OperandAt.region .stack 408 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 96#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x60)) (0x112158 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 408#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 96#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((orR64M64Effect 0x112158 0 (.sib 4 none 0 (.d8 0x60))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11215d, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11215d : Checked Allowed p11215d := by
  apply Checked.row row11215d
  ·
    apply OperandAt.region .stack 416 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 104#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x68)) (0x11215d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 416#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 104#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((orR64M64Effect 0x11215d 0 (.sib 4 none 0 (.d8 0x68))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112162, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112162 : Checked Allowed p112162 := by
  apply Checked.row row112162
  ·
    apply OperandAt.region .stack 424 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x70)) (0x112162 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 424#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((orR64M64Effect 0x112162 0 (.sib 4 none 0 (.d8 0x70))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p112167, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112167 : Checked Allowed p112167 := by
  apply Checked.row row112167
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((atFlags (condHolds 4) (setccR8Effect 0x112167 3 0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11216a, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11216a : Checked Allowed p11216a := by
  apply Checked.row row11216a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((andR8R8Effect 0x11216a 2 0 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p11216c, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11216c : Checked Allowed p11216c := by
  apply Checked.row row11216c
  ·
    apply OperandAt.region .output 32 (by decide) (by decide)
    · intro s r old
      have vr14 : (r.GPR[gprIndex 14] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 14),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 14]) 32#64 = _
      rw [vr14]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 14 (.d8 0x20)) (0x11216c + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 32#64 := by
      have vr14 : (r.GPR[gprIndex 14] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 14),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 14]) 32#64 = _
      rw [vr14]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,32,1⟩)).writes s (((movM8R8Effect 0x11216c 4 0 (.base 14 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p112170, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.output,32,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112170 : Checked Allowed p112170 := by
  apply Checked.row row112170
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm32Effect 0x112170 4 0x158) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p112177, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 656))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 656#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 344#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112177 : Checked Allowed p112177 := by
  apply Checked.row row112177
  ·
    apply OperandAt.region .stack 656 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 656#64 := old ((.reg 4),(.relative .stack 656)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 656#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 656#64 := old ((.reg 4),(.relative .stack 656)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x112177 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p112178, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 664))]) (c := (Changes.mk [4,3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 664#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 656#64 := old ((.reg 4),(.relative .stack 656)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112178 : Checked Allowed p112178 := by
  apply Checked.row row112178
  ·
    apply OperandAt.region .stack 664 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 664#64 := old ((.reg 4),(.relative .stack 664)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 664#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 664#64 := old ((.reg 4),(.relative .stack 664)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x112178 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,12]; decide)
    refine ⟨p11217a, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 672))]) (c := (Changes.mk [4,12] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 672#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 664#64 := old ((.reg 4),(.relative .stack 664)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11217a : Checked Allowed p11217a := by
  apply Checked.row row11217a
  ·
    apply OperandAt.region .stack 672 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 672#64 := old ((.reg 4),(.relative .stack 672)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 672#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 672#64 := old ((.reg 4),(.relative .stack 672)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,13] none).writes s (((popR64Effect 0x11217a 2 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,13]; decide)
    refine ⟨p11217c, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 680))]) (c := (Changes.mk [4,13] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 680#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 672#64 := old ((.reg 4),(.relative .stack 672)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11217c : Checked Allowed p11217c := by
  apply Checked.row row11217c
  ·
    apply OperandAt.region .stack 680 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 680#64 := old ((.reg 4),(.relative .stack 680)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 680#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 680#64 := old ((.reg 4),(.relative .stack 680)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,14] none).writes s (((popR64Effect 0x11217c 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,14]; decide)
    refine ⟨p11217e, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 688))]) (c := (Changes.mk [4,14] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 688#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 680#64 := old ((.reg 4),(.relative .stack 680)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11217e : Checked Allowed p11217e := by
  apply Checked.row row11217e
  ·
    apply OperandAt.region .stack 688 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 688#64 := old ((.reg 4),(.relative .stack 688)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 688#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 688#64 := old ((.reg 4),(.relative .stack 688)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,15] none).writes s (((popR64Effect 0x11217e 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,15]; decide)
    refine ⟨p112180, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 696))]) (c := (Changes.mk [4,15] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 696#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 688#64 := old ((.reg 4),(.relative .stack 688)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage068 : ∀ pt ∈ points068, Checked Allowed pt := by
  simp only [points068, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1120ef, checked_p1120f2, checked_p1120f5, checked_p1120f8, checked_p1120fb, checked_p1120fd, checked_p112103, checked_p112108, checked_p112110, checked_p112118, checked_p112120, checked_p112128, checked_p11212b, checked_p11212f, checked_p112137, checked_p11213f, checked_p112142, checked_p11214a, checked_p11214f, checked_p112154, checked_p112158, checked_p11215d, checked_p112162, checked_p112167, checked_p11216a, checked_p11216c, checked_p112170, checked_p112177, checked_p112178, checked_p11217a, checked_p11217c, checked_p11217e⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
