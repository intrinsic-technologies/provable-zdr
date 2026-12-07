-- Generated from the linked coordinate Montgomery multiplier.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Rows.Page007

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

theorem checked_p1091c3 : Checked p1091c3 p1091c8 := by
  apply Checked.row row1091c3
  ·
    apply OperandAt.region .stack 72 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 72#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x48)) (0x1091c3 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 72#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 72#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1091c3 5 (.sib 4 none 0 (.d8 0x48))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091c8 : Checked p1091c8 p1091cb := by
  apply Checked.row row1091c8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x1091c8 6 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091cb : Checked p1091cb p1091ce := by
  apply Checked.row row1091cb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x1091cb 10 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091ce : Checked p1091ce p1091d2 := by
  apply Checked.row row1091ce
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((leaR64Effect 0x1091ce 9 (.sib 0 (some 11) 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091d2 : Checked p1091d2 p1091d8 := by
  apply Checked.row row1091d2
  ·
    apply OperandAt.region .stack 80 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 80#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x50)) (0x1091d2 + BitVec.ofNat 64 6)) : Address).eval r = Area.stack.base s + 80#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 80#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((imulR64M64Effect 0x1091d2 6 9 (.sib 4 none 0 (.d8 0x50))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091d8 : Checked p1091d8 p1091db := by
  apply Checked.row row1091d8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1091d8 0 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091db : Checked p1091db p1091e0 := by
  apply Checked.row row1091db
  ·
    apply OperandAt.region .stack 48 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 48#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x30)) (0x1091db + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 48#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 48#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1091db 5 (.sib 4 none 0 (.d8 0x30))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091e0 : Checked p1091e0 p1091e3 := by
  apply Checked.row row1091e0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((movR64R64Effect 0x1091e0 8 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091e3 : Checked p1091e3 p1091e6 := by
  apply Checked.row row1091e3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x1091e3 13 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091e6 : Checked p1091e6 p1091e9 := by
  apply Checked.row row1091e6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((addR64R64Effect 0x1091e6 11 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091e9 : Checked p1091e9 p1091ec := by
  apply Checked.row row1091e9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x1091e9 8 6)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091ec : Checked p1091ec p1091f0 := by
  apply Checked.row row1091ec
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x1091ec 13 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091f0 : Checked p1091f0 p1091f3 := by
  apply Checked.row row1091f0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1091f0 0 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091f3 : Checked p1091f3 p1091f8 := by
  apply Checked.row row1091f3
  ·
    apply OperandAt.region .stack 32 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x1091f3 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 32#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x1091f3 5 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091f8 : Checked p1091f8 p1091fb := by
  apply Checked.row row1091f8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR64R64Effect 0x1091f8 5 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091fb : Checked p1091fb p1091fe := by
  apply Checked.row row1091fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x1091fb 6 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1091fe : Checked p1091fe p109201 := by
  apply Checked.row row1091fe
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1091fe 0 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109201 : Checked p109201 p109206 := by
  apply Checked.row row109201
  ·
    apply OperandAt.region .stack 16 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x109201 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 16#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0,2] none).writes s (((mulM64Effect 0x109201 5 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0,2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109206 : Checked p109206 p109209 := by
  apply Checked.row row109206
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x109206 3 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109209 : Checked p109209 p10920c := by
  apply Checked.row row109209
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x109209 10 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10920c : Checked p10920c p10920f := by
  apply Checked.row row10920c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((addR64R64Effect 0x10920c 5 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10920f : Checked p10920f p109213 := by
  apply Checked.row row10920f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x10920f 13 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109213 : Checked p109213 p109216 := by
  apply Checked.row row109213
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((addR64R64Effect 0x109213 6 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p109216 : Checked p109216 p10921a := by
  apply Checked.row row109216
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x109216 5 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem block007 : Block 24 p1091c3 p10921a :=
  .cons checked_p1091c3 ( .cons checked_p1091c8 ( .cons checked_p1091cb ( .cons checked_p1091ce ( .cons checked_p1091d2 ( .cons checked_p1091d8 ( .cons checked_p1091db ( .cons checked_p1091e0 ( .cons checked_p1091e3 ( .cons checked_p1091e6 ( .cons checked_p1091e9 ( .cons checked_p1091ec ( .cons checked_p1091f0 ( .cons checked_p1091f3 ( .cons checked_p1091f8 ( .cons checked_p1091fb ( .cons checked_p1091fe ( .cons checked_p109201 ( .cons checked_p109206 ( .cons checked_p109209 ( .cons checked_p10920c ( .cons checked_p10920f ( .cons checked_p109213 ( .cons checked_p109216 (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
