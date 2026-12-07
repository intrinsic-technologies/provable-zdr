-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page021

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p11193a_111e2e : Checked Allowed p11193a_111e2e := by
  apply Checked.row row11193a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x11193a 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p11193d_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11193a_111e7a : Checked Allowed p11193a_111e7a := by
  apply Checked.row row11193a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((negR64Effect 0x11193a 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p11193d_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11193d_111e2e : Checked Allowed p11193d_111e2e := by
  apply Checked.row row11193d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((andR64R64Effect 0x11193d 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111940_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11193d_111e7a : Checked Allowed p11193d_111e7a := by
  apply Checked.row row11193d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((andR64R64Effect 0x11193d 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111940_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111940_111e2e : Checked Allowed p111940_111e2e := by
  apply Checked.row row111940
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((xorR64R64Effect 0x111940 13 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111943_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111940_111e7a : Checked Allowed p111940_111e7a := by
  apply Checked.row row111940
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((xorR64R64Effect 0x111940 13 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p111943_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111943_111e2e : Checked Allowed p111943_111e2e := by
  apply Checked.row row111943
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR32R32Effect 0x111943 2 0 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111945_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111943_111e7a : Checked Allowed p111943_111e7a := by
  apply Checked.row row111943
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR32R32Effect 0x111943 2 0 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111945_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111945_111e2e : Checked Allowed p111945_111e2e := by
  apply Checked.row row111945
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x111945 10 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111948_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111945_111e7a : Checked Allowed p111945_111e7a := by
  apply Checked.row row111945
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x111945 10 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p111948_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111948_111e2e : Checked Allowed p111948_111e2e := by
  apply Checked.row row111948
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x111948 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11194a_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111948_111e7a : Checked Allowed p111948_111e7a := by
  apply Checked.row row111948
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x111948 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11194a_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11194a_111e2e : Checked Allowed p11194a_111e2e := by
  apply Checked.row row11194a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((shlR64ClEffect 0x11194a 3 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p11194d_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11194a_111e7a : Checked Allowed p11194a_111e7a := by
  apply Checked.row row11194a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((shlR64ClEffect 0x11194a 3 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p11194d_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11194d_111e2e : Checked Allowed p11194d_111e2e := by
  apply Checked.row row11194d
  ·
    apply OperandAt.region .stack 192 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 72#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x48)) (0x11194d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 192#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 72#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movR64M64Effect 0x11194d 6 (.sib 4 none 0 (.d8 0x48))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111952_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11194d_111e7a : Checked Allowed p11194d_111e7a := by
  apply Checked.row row11194d
  ·
    apply OperandAt.region .stack 192 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 72#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x48)) (0x11194d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 192#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 72#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movR64M64Effect 0x11194d 6 (.sib 4 none 0 (.d8 0x48))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111952_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111952_111e2e : Checked Allowed p111952_111e2e := by
  apply Checked.row row111952
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((xorR64R64Effect 0x111952 3 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p111955_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111952_111e7a : Checked Allowed p111952_111e7a := by
  apply Checked.row row111952
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((xorR64R64Effect 0x111952 3 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p111955_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111955_111e2e : Checked Allowed p111955_111e2e := by
  apply Checked.row row111955
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((negR64Effect 0x111955 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111958_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111955_111e7a : Checked Allowed p111955_111e7a := by
  apply Checked.row row111955
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((negR64Effect 0x111955 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111958_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111958_111e2e : Checked Allowed p111958_111e2e := by
  apply Checked.row row111958
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((movR64R64Effect 0x111958 11 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11195b_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111958_111e7a : Checked Allowed p111958_111e7a := by
  apply Checked.row row111958
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((movR64R64Effect 0x111958 11 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11195b_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11195b_111e2e : Checked Allowed p11195b_111e2e := by
  apply Checked.row row11195b
  ·
    apply OperandAt.region .stack 188 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x44)) (0x11195b + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 188#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [5] none).writes s (((movR32M32LowEffect 0x11195b 5 (.sib 4 none 0 (.d8 0x44))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11195f_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11195b_111e7a : Checked Allowed p11195b_111e7a := by
  apply Checked.row row11195b
  ·
    apply OperandAt.region .stack 188 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x44)) (0x11195b + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 188#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 68#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [5] none).writes s (((movR32M32LowEffect 0x11195b 5 (.sib 4 none 0 (.d8 0x44))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p11195f_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11195f_111e2e : Checked Allowed p11195f_111e2e := by
  apply Checked.row row11195f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x11195f 2 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111961_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11195f_111e7a : Checked Allowed p11195f_111e7a := by
  apply Checked.row row11195f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x11195f 2 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111961_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111961_111e2e : Checked Allowed p111961_111e2e := by
  apply Checked.row row111961
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((shrR64ClEffect 0x111961 3 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111964_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111961_111e7a : Checked Allowed p111961_111e7a := by
  apply Checked.row row111961
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((shrR64ClEffect 0x111961 3 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111964_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111964_111e2e : Checked Allowed p111964_111e2e := by
  apply Checked.row row111964
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x111964 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111966_111e2e, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111964_111e7a : Checked Allowed p111964_111e7a := by
  apply Checked.row row111964
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x111964 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111966_111e7a, ⟨points049,List.mem_of_getElem? (i := 49) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111966_111e2e : Checked Allowed p111966_111e2e := by
  apply Checked.row row111966
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((shlR64ClEffect 0x111966 3 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111969_111e2e, ⟨points050,List.mem_of_getElem? (i := 50) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111966_111e7a : Checked Allowed p111966_111e7a := by
  apply Checked.row row111966
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((shlR64ClEffect 0x111966 3 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111969_111e7a, ⟨points050,List.mem_of_getElem? (i := 50) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage049 : ∀ pt ∈ points049, Checked Allowed pt := by
  simp only [points049, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p11193a_111e2e, checked_p11193a_111e7a, checked_p11193d_111e2e, checked_p11193d_111e7a, checked_p111940_111e2e, checked_p111940_111e7a, checked_p111943_111e2e, checked_p111943_111e7a, checked_p111945_111e2e, checked_p111945_111e7a, checked_p111948_111e2e, checked_p111948_111e7a, checked_p11194a_111e2e, checked_p11194a_111e7a, checked_p11194d_111e2e, checked_p11194d_111e7a, checked_p111952_111e2e, checked_p111952_111e7a, checked_p111955_111e2e, checked_p111955_111e7a, checked_p111958_111e2e, checked_p111958_111e7a, checked_p11195b_111e2e, checked_p11195b_111e7a, checked_p11195f_111e2e, checked_p11195f_111e7a, checked_p111961_111e2e, checked_p111961_111e7a, checked_p111964_111e2e, checked_p111964_111e7a, checked_p111966_111e2e, checked_p111966_111e7a⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
