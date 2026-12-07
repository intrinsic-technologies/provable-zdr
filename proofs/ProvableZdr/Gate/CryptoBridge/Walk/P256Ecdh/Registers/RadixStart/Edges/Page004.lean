-- Generated from the linked ECDH RadixStart instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Rows.Page004

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

theorem checked_p10b871 : Checked layout p10b871 p10b873 := by
  apply Checked.row row10b871
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [6] none).writes s (((movR32R32Effect 0x10b871 2 6 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [6] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b873 : Checked layout p10b873 p10b877 := by
  apply Checked.row row10b873
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [6] none).writes s (((andR8Imm8Effect 0x10b873 4 6 0xf) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [6] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b877 : Checked layout p10b877 p10b87c := by
  apply Checked.row row10b877
  ·
    apply OperandAt.region .stack 70 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 30#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x1e)) (0x10b877 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 70#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 30#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,70,1⟩)).writes s (((movM8R8Effect 0x10b877 5 6 (.sib 4 none 0 (.d8 0x1e))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,70,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b87c : Checked layout p10b87c p10b87f := by
  apply Checked.row row10b87c
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((shrR8Effect 0x10b87c 3 2 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b87f : Checked layout p10b87f p10b883 := by
  apply Checked.row row10b87f
  ·
    apply OperandAt.region .stack 71 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 31#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x1f)) (0x10b87f + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 71#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 31#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,71,1⟩)).writes s (((movM8R8Effect 0x10b87f 4 2 (.sib 4 none 0 (.d8 0x1f))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,71,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b883 : Checked layout p10b883 p10b885 := by
  apply Checked.row row10b883
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b883 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b885 : Checked layout p10b885 p10b888 := by
  apply Checked.row row10b885
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b885 3 2 0xf) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b888 : Checked layout p10b888 p10b88c := by
  apply Checked.row row10b888
  ·
    apply OperandAt.region .stack 72 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x10b888 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 72#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,72,1⟩)).writes s (((movM8R8Effect 0x10b888 4 2 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,72,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b88c : Checked layout p10b88c p10b88f := by
  apply Checked.row row10b88c
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b88c 3 1 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [1] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b88f : Checked layout p10b88f p10b893 := by
  apply Checked.row row10b88f
  ·
    apply OperandAt.region .stack 73 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 33#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x21)) (0x10b88f + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 73#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 33#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,73,1⟩)).writes s (((movM8R8Effect 0x10b88f 4 1 (.sib 4 none 0 (.d8 0x21))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,73,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b893 : Checked layout p10b893 p10b898 := by
  apply Checked.row row10b893
  ·
    apply OperandAt.region .stack 138 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 98#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x62)) (0x10b893 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 138#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 98#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b893 5 1 (.sib 4 none 0 (.d8 0x62))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [1] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b898 : Checked layout p10b898 p10b89a := by
  apply Checked.row row10b898
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b898 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b89a : Checked layout p10b89a p10b89d := by
  apply Checked.row row10b89a
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b89a 3 2 0xf) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b89d : Checked layout p10b89d p10b8a1 := by
  apply Checked.row row10b89d
  ·
    apply OperandAt.region .stack 74 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 34#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x22)) (0x10b89d + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 74#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 34#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,74,1⟩)).writes s (((movM8R8Effect 0x10b89d 4 2 (.sib 4 none 0 (.d8 0x22))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,74,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8a1 : Checked layout p10b8a1 p10b8a4 := by
  apply Checked.row row10b8a1
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b8a1 3 1 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [1] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8a4 : Checked layout p10b8a4 p10b8a8 := by
  apply Checked.row row10b8a4
  ·
    apply OperandAt.region .stack 75 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 35#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x23)) (0x10b8a4 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 75#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 35#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,75,1⟩)).writes s (((movM8R8Effect 0x10b8a4 4 1 (.sib 4 none 0 (.d8 0x23))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,75,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8a8 : Checked layout p10b8a8 p10b8ad := by
  apply Checked.row row10b8a8
  ·
    apply OperandAt.region .stack 137 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 97#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x61)) (0x10b8a8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 137#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 97#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b8a8 5 1 (.sib 4 none 0 (.d8 0x61))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [1] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8ad : Checked layout p10b8ad p10b8af := by
  apply Checked.row row10b8ad
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b8ad 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8af : Checked layout p10b8af p10b8b2 := by
  apply Checked.row row10b8af
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b8af 3 2 0xf) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8b2 : Checked layout p10b8b2 p10b8b6 := by
  apply Checked.row row10b8b2
  ·
    apply OperandAt.region .stack 76 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 36#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x24)) (0x10b8b2 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 76#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 36#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,76,1⟩)).writes s (((movM8R8Effect 0x10b8b2 4 2 (.sib 4 none 0 (.d8 0x24))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,76,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8b6 : Checked layout p10b8b6 p10b8b9 := by
  apply Checked.row row10b8b6
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b8b6 3 1 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [1] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8b9 : Checked layout p10b8b9 p10b8bd := by
  apply Checked.row row10b8b9
  ·
    apply OperandAt.region .stack 77 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 37#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x25)) (0x10b8b9 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 77#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 37#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,77,1⟩)).writes s (((movM8R8Effect 0x10b8b9 4 1 (.sib 4 none 0 (.d8 0x25))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,77,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8bd : Checked layout p10b8bd p10b8c2 := by
  apply Checked.row row10b8bd
  ·
    apply OperandAt.region .stack 136 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 96#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x60)) (0x10b8bd + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 96#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b8bd 5 1 (.sib 4 none 0 (.d8 0x60))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [1] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b8c2 : Checked layout p10b8c2 p10b8c4 := by
  apply Checked.row row10b8c2
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b8c2 2 2 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem block004 : Block layout 24 p10b871 p10b8c4 :=
  .cons checked_p10b871 ( .cons checked_p10b873 ( .cons checked_p10b877 ( .cons checked_p10b87c ( .cons checked_p10b87f ( .cons checked_p10b883 ( .cons checked_p10b885 ( .cons checked_p10b888 ( .cons checked_p10b88c ( .cons checked_p10b88f ( .cons checked_p10b893 ( .cons checked_p10b898 ( .cons checked_p10b89a ( .cons checked_p10b89d ( .cons checked_p10b8a1 ( .cons checked_p10b8a4 ( .cons checked_p10b8a8 ( .cons checked_p10b8ad ( .cons checked_p10b8af ( .cons checked_p10b8b2 ( .cons checked_p10b8b6 ( .cons checked_p10b8b9 ( .cons checked_p10b8bd ( .cons checked_p10b8c2 (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
