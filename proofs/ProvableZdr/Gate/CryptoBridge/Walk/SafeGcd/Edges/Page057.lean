-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page026

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111aec_111e2e : Checked Allowed p111aec_111e2e := by
  apply Checked.row row111aec
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111aec + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movzxR32M8Effect 0x111aec 5 2 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111af1_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111aec_111e7a : Checked Allowed p111aec_111e7a := by
  apply Checked.row row111aec
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111aec + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movzxR32M8Effect 0x111aec 5 2 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111af1_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111af1_111e2e : Checked Allowed p111af1_111e2e := by
  apply Checked.row row111af1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR64R64Effect 0x111af1 12 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111af4_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111af1_111e7a : Checked Allowed p111af1_111e7a := by
  apply Checked.row row111af1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((xorR64R64Effect 0x111af1 12 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p111af4_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111af4_111e2e : Checked Allowed p111af4_111e2e := by
  apply Checked.row row111af4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((negR64Effect 0x111af4 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111af7_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111af4_111e7a : Checked Allowed p111af4_111e7a := by
  apply Checked.row row111af4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((negR64Effect 0x111af4 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111af7_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111af7_111e2e : Checked Allowed p111af7_111e2e := by
  apply Checked.row row111af7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((andR64R64Effect 0x111af7 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111afa_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111af7_111e7a : Checked Allowed p111af7_111e7a := by
  apply Checked.row row111af7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((andR64R64Effect 0x111af7 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111afa_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111afa_111e2e : Checked Allowed p111afa_111e2e := by
  apply Checked.row row111afa
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((xorR64R64Effect 0x111afa 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111afd_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111afa_111e7a : Checked Allowed p111afa_111e7a := by
  apply Checked.row row111afa
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((xorR64R64Effect 0x111afa 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111afd_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111afd_111e2e : Checked Allowed p111afd_111e2e := by
  apply Checked.row row111afd
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111afd + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((movM8R8Effect 0x111afd 4 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111b01_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111afd_111e7a : Checked Allowed p111afd_111e7a := by
  apply Checked.row row111afd
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111afd + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,1⟩)).writes s (((movM8R8Effect 0x111afd 4 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111b01_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,136,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b01_111e2e : Checked Allowed p111b01_111e2e := by
  apply Checked.row row111b01
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111b01 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x111b01 5 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b06_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b01_111e7a : Checked Allowed p111b01_111e7a := by
  apply Checked.row row111b01
  ·
    apply OperandAt.region .stack 136 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111b01 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x111b01 5 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b06_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b06_111e2e : Checked Allowed p111b06_111e2e := by
  apply Checked.row row111b06
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR64R64Effect 0x111b06 11 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111b09_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b06_111e7a : Checked Allowed p111b06_111e7a := by
  apply Checked.row row111b06
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((xorR64R64Effect 0x111b06 11 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111b09_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b09_111e2e : Checked Allowed p111b09_111e2e := by
  apply Checked.row row111b09
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((negR64Effect 0x111b09 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b0c_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b09_111e7a : Checked Allowed p111b09_111e7a := by
  apply Checked.row row111b09
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((negR64Effect 0x111b09 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b0c_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b0c_111e2e : Checked Allowed p111b0c_111e2e := by
  apply Checked.row row111b0c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x111b0c 1 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b0f_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b0c_111e7a : Checked Allowed p111b0c_111e7a := by
  apply Checked.row row111b0c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((andR64R64Effect 0x111b0c 1 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b0f_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b0f_111e2e : Checked Allowed p111b0f_111e2e := by
  apply Checked.row row111b0f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((xorR64R64Effect 0x111b0f 1 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b12_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b0f_111e7a : Checked Allowed p111b0f_111e7a := by
  apply Checked.row row111b0f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((xorR64R64Effect 0x111b0f 1 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111b12_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b12_111e2e : Checked Allowed p111b12_111e2e := by
  apply Checked.row row111b12
  ·
    apply OperandAt.region .stack 232 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x70)) (0x111b12 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 232#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movR64M64Effect 0x111b12 6 (.sib 4 none 0 (.d8 0x70))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111b17_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 6),(.relative .stack 320))]) (c := (Changes.mk [6] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64
        have upd : (t.GPR[gprIndex 6] : BitVec 64) = memLoad r.external (((.operand (.sib 4 none 0 (.d8 0x70)) (0x111b12 + BitVec.ofNat 64 5)) : Address).eval r) 64 := held.writes
        rw [loc] at upd
        have w232 : memLoad r.external (Area.stack.base s + 232#64) 64 = Area.stack.base s + 320#64 := old ((.slot 232),(.relative .stack 320)) (by decide)
        exact upd.trans w232
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b12_111e7a : Checked Allowed p111b12_111e7a := by
  apply Checked.row row111b12
  ·
    apply OperandAt.region .stack 232 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x70)) (0x111b12 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 232#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movR64M64Effect 0x111b12 6 (.sib 4 none 0 (.d8 0x70))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111b17_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 6),(.relative .stack 360))]) (c := (Changes.mk [6] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64
        have upd : (t.GPR[gprIndex 6] : BitVec 64) = memLoad r.external (((.operand (.sib 4 none 0 (.d8 0x70)) (0x111b12 + BitVec.ofNat 64 5)) : Address).eval r) 64 := held.writes
        rw [loc] at upd
        have w232 : memLoad r.external (Area.stack.base s + 232#64) 64 = Area.stack.base s + 360#64 := old ((.slot 232),(.relative .stack 360)) (by decide)
        exact upd.trans w232
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b17_111e2e : Checked Allowed p111b17_111e2e := by
  apply Checked.row row111b17
  ·
    apply OperandAt.region .stack 320 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x111b17 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 320#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,320,8⟩)).writes s (((movM64R64Effect 0x111b17 8 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b1a_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,320,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b17_111e7a : Checked Allowed p111b17_111e7a := by
  apply Checked.row row111b17
  ·
    apply OperandAt.region .stack 360 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x111b17 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 360#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,360,8⟩)).writes s (((movM64R64Effect 0x111b17 8 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b1a_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,360,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b1a_111e2e : Checked Allowed p111b1a_111e2e := by
  apply Checked.row row111b1a
  ·
    apply OperandAt.region .stack 328 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x8)) (0x111b1a + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 328#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,328,8⟩)).writes s (((movM64R64Effect 0x111b1a 0 (.base 6 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b1e_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,328,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b1a_111e7a : Checked Allowed p111b1a_111e7a := by
  apply Checked.row row111b1a
  ·
    apply OperandAt.region .stack 368 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x8)) (0x111b1a + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 368#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,368,8⟩)).writes s (((movM64R64Effect 0x111b1a 0 (.base 6 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b1e_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,368,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b1e_111e2e : Checked Allowed p111b1e_111e2e := by
  apply Checked.row row111b1e
  ·
    apply OperandAt.region .stack 336 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x10)) (0x111b1e + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 336#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,336,8⟩)).writes s (((movM64R64Effect 0x111b1e 2 (.base 6 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b22_111e2e, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,336,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b1e_111e7a : Checked Allowed p111b1e_111e7a := by
  apply Checked.row row111b1e
  ·
    apply OperandAt.region .stack 376 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x10)) (0x111b1e + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 376#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,376,8⟩)).writes s (((movM64R64Effect 0x111b1e 2 (.base 6 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b22_111e7a, ⟨points057,List.mem_of_getElem? (i := 57) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,376,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b22_111e2e : Checked Allowed p111b22_111e2e := by
  apply Checked.row row111b22
  ·
    apply OperandAt.region .stack 344 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x111b22 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 344#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 6),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,344,8⟩)).writes s (((movM64R64Effect 0x111b22 1 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b26_111e2e, ⟨points058,List.mem_of_getElem? (i := 58) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,344,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b22_111e7a : Checked Allowed p111b22_111e7a := by
  apply Checked.row row111b22
  ·
    apply OperandAt.region .stack 384 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x111b22 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 384#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 6),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,384,8⟩)).writes s (((movM64R64Effect 0x111b22 1 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b26_111e7a, ⟨points058,List.mem_of_getElem? (i := 58) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,384,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage057 : ∀ pt ∈ points057, Checked Allowed pt := by
  simp only [points057, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111aec_111e2e, checked_p111aec_111e7a, checked_p111af1_111e2e, checked_p111af1_111e7a, checked_p111af4_111e2e, checked_p111af4_111e7a, checked_p111af7_111e2e, checked_p111af7_111e7a, checked_p111afa_111e2e, checked_p111afa_111e7a, checked_p111afd_111e2e, checked_p111afd_111e7a, checked_p111b01_111e2e, checked_p111b01_111e7a, checked_p111b06_111e2e, checked_p111b06_111e7a, checked_p111b09_111e2e, checked_p111b09_111e7a, checked_p111b0c_111e2e, checked_p111b0c_111e7a, checked_p111b0f_111e2e, checked_p111b0f_111e7a, checked_p111b12_111e2e, checked_p111b12_111e7a, checked_p111b17_111e2e, checked_p111b17_111e7a, checked_p111b1a_111e2e, checked_p111b1a_111e7a, checked_p111b1e_111e2e, checked_p111b1e_111e7a, checked_p111b22_111e2e, checked_p111b22_111e7a⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
