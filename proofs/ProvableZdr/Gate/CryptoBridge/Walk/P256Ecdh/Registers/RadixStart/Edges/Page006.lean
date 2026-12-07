-- Generated from the linked ECDH RadixStart instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Rows.Page006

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

theorem checked_p10b918 : Checked layout p10b918 p10b91b := by
  apply Checked.row row10b918
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b918 3 2 0xf) r).writes) := by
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

theorem checked_p10b91b : Checked layout p10b91b p10b91f := by
  apply Checked.row row10b91b
  ·
    apply OperandAt.region .stack 86 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 46#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x2e)) (0x10b91b + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 86#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 46#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,86,1⟩)).writes s (((movM8R8Effect 0x10b91b 4 2 (.sib 4 none 0 (.d8 0x2e))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,86,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b91f : Checked layout p10b91f p10b922 := by
  apply Checked.row row10b91f
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b91f 3 1 4) r).writes) := by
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

theorem checked_p10b922 : Checked layout p10b922 p10b926 := by
  apply Checked.row row10b922
  ·
    apply OperandAt.region .stack 87 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 47#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x2f)) (0x10b922 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 87#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 47#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,87,1⟩)).writes s (((movM8R8Effect 0x10b922 4 1 (.sib 4 none 0 (.d8 0x2f))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,87,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b926 : Checked layout p10b926 p10b92b := by
  apply Checked.row row10b926
  ·
    apply OperandAt.region .stack 131 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 91#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x5b)) (0x10b926 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 131#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 91#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b926 5 1 (.sib 4 none 0 (.d8 0x5b))) r).writes) := by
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

theorem checked_p10b92b : Checked layout p10b92b p10b92d := by
  apply Checked.row row10b92b
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b92b 2 2 1) r).writes) := by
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

theorem checked_p10b92d : Checked layout p10b92d p10b930 := by
  apply Checked.row row10b92d
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b92d 3 2 0xf) r).writes) := by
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

theorem checked_p10b930 : Checked layout p10b930 p10b934 := by
  apply Checked.row row10b930
  ·
    apply OperandAt.region .stack 88 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 48#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x30)) (0x10b930 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 88#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 48#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,88,1⟩)).writes s (((movM8R8Effect 0x10b930 4 2 (.sib 4 none 0 (.d8 0x30))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,88,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b934 : Checked layout p10b934 p10b937 := by
  apply Checked.row row10b934
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b934 3 1 4) r).writes) := by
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

theorem checked_p10b937 : Checked layout p10b937 p10b93b := by
  apply Checked.row row10b937
  ·
    apply OperandAt.region .stack 89 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 49#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x31)) (0x10b937 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 89#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 49#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,89,1⟩)).writes s (((movM8R8Effect 0x10b937 4 1 (.sib 4 none 0 (.d8 0x31))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,89,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b93b : Checked layout p10b93b p10b940 := by
  apply Checked.row row10b93b
  ·
    apply OperandAt.region .stack 130 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 90#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x5a)) (0x10b93b + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 130#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 90#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b93b 5 1 (.sib 4 none 0 (.d8 0x5a))) r).writes) := by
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

theorem checked_p10b940 : Checked layout p10b940 p10b942 := by
  apply Checked.row row10b940
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b940 2 2 1) r).writes) := by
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

theorem checked_p10b942 : Checked layout p10b942 p10b945 := by
  apply Checked.row row10b942
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b942 3 2 0xf) r).writes) := by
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

theorem checked_p10b945 : Checked layout p10b945 p10b949 := by
  apply Checked.row row10b945
  ·
    apply OperandAt.region .stack 90 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 50#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x32)) (0x10b945 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 90#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 50#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,90,1⟩)).writes s (((movM8R8Effect 0x10b945 4 2 (.sib 4 none 0 (.d8 0x32))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,90,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b949 : Checked layout p10b949 p10b94c := by
  apply Checked.row row10b949
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b949 3 1 4) r).writes) := by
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

theorem checked_p10b94c : Checked layout p10b94c p10b950 := by
  apply Checked.row row10b94c
  ·
    apply OperandAt.region .stack 91 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 51#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x33)) (0x10b94c + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 91#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 51#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,91,1⟩)).writes s (((movM8R8Effect 0x10b94c 4 1 (.sib 4 none 0 (.d8 0x33))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,91,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b950 : Checked layout p10b950 p10b955 := by
  apply Checked.row row10b950
  ·
    apply OperandAt.region .stack 129 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 89#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x59)) (0x10b950 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 129#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 89#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b950 5 1 (.sib 4 none 0 (.d8 0x59))) r).writes) := by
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

theorem checked_p10b955 : Checked layout p10b955 p10b957 := by
  apply Checked.row row10b955
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b955 2 2 1) r).writes) := by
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

theorem checked_p10b957 : Checked layout p10b957 p10b95a := by
  apply Checked.row row10b957
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b957 3 2 0xf) r).writes) := by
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

theorem checked_p10b95a : Checked layout p10b95a p10b95e := by
  apply Checked.row row10b95a
  ·
    apply OperandAt.region .stack 92 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 52#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x34)) (0x10b95a + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 92#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 52#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,92,1⟩)).writes s (((movM8R8Effect 0x10b95a 4 2 (.sib 4 none 0 (.d8 0x34))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,92,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b95e : Checked layout p10b95e p10b961 := by
  apply Checked.row row10b95e
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b95e 3 1 4) r).writes) := by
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

theorem checked_p10b961 : Checked layout p10b961 p10b965 := by
  apply Checked.row row10b961
  ·
    apply OperandAt.region .stack 93 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 53#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x35)) (0x10b961 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 93#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 53#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,93,1⟩)).writes s (((movM8R8Effect 0x10b961 4 1 (.sib 4 none 0 (.d8 0x35))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,93,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b965 : Checked layout p10b965 p10b96a := by
  apply Checked.row row10b965
  ·
    apply OperandAt.region .stack 128 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 88#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x58)) (0x10b965 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 88#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b965 5 1 (.sib 4 none 0 (.d8 0x58))) r).writes) := by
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

theorem checked_p10b96a : Checked layout p10b96a p10b96c := by
  apply Checked.row row10b96a
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b96a 2 2 1) r).writes) := by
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

theorem block006 : Block layout 24 p10b918 p10b96c :=
  .cons checked_p10b918 ( .cons checked_p10b91b ( .cons checked_p10b91f ( .cons checked_p10b922 ( .cons checked_p10b926 ( .cons checked_p10b92b ( .cons checked_p10b92d ( .cons checked_p10b930 ( .cons checked_p10b934 ( .cons checked_p10b937 ( .cons checked_p10b93b ( .cons checked_p10b940 ( .cons checked_p10b942 ( .cons checked_p10b945 ( .cons checked_p10b949 ( .cons checked_p10b94c ( .cons checked_p10b950 ( .cons checked_p10b955 ( .cons checked_p10b957 ( .cons checked_p10b95a ( .cons checked_p10b95e ( .cons checked_p10b961 ( .cons checked_p10b965 ( .cons checked_p10b96a (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
