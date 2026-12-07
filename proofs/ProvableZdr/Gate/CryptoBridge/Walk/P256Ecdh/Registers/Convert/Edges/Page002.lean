-- Generated from the linked ECDH Convert instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Rows.Page002

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

theorem checked_p107da2 : Checked layout p107da2 p107da5 := by
  apply Checked.row row107da2
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x107da2 3 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [3] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107da5 : Checked layout p107da5 p107da8 := by
  apply Checked.row row107da5
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [9] none).writes s (((movR64R64Effect 0x107da5 9 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [9] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107da8 : Checked layout p107da8 p107dab := by
  apply Checked.row row107da8
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x107da8 9 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [9] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dab : Checked layout p107dab p107daf := by
  apply Checked.row row107dab
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [3] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dab 3 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [3] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107daf : Checked layout p107daf p107db2 := by
  apply Checked.row row107daf
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x107daf 0 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [0] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107db2 : Checked layout p107db2 p107db5 := by
  apply Checked.row row107db2
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0,2] none).writes s (((mulR64Effect 0x107db2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [0,2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107db5 : Checked layout p107db5 p107db8 := by
  apply Checked.row row107db5
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [10] none).writes s (((movR64R64Effect 0x107db5 10 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [10] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107db8 : Checked layout p107db8 p107dbb := by
  apply Checked.row row107db8
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [8] none).writes s (((movR64R64Effect 0x107db8 8 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [8] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dbb : Checked layout p107dbb p107dbe := by
  apply Checked.row row107dbb
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [8] none).writes s (((addR64R64Effect 0x107dbb 8 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [8] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dbe : Checked layout p107dbe p107dc2 := by
  apply Checked.row row107dbe
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [10] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dbe 10 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [10] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dc2 : Checked layout p107dc2 p107dc5 := by
  apply Checked.row row107dc2
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [9] none).writes s (((addR64R64Effect 0x107dc2 9 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [9] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dc5 : Checked layout p107dc5 p107dc8 := by
  apply Checked.row row107dc5
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [3] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x107dc5 3 1)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [3] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dc8 : Checked layout p107dc8 p107dcc := by
  apply Checked.row row107dc8
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [8] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dc8 8 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [8] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dcc : Checked layout p107dcc p107dd0 := by
  apply Checked.row row107dcc
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [10] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107dcc 10 0x0)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [10] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dd0 : Checked layout p107dd0 p107dd3 := by
  apply Checked.row row107dd0
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [11] none).writes s (((xorR32R32Effect 0x107dd0 3 11 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [11] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dd3 : Checked layout p107dd3 p107dd7 := by
  apply Checked.row row107dd3
  ·
    apply OperandAt.region .input 24 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x107dd3 + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 24#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((addR64M64Effect 0x107dd3 9 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [9] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dd7 : Checked layout p107dd7 p107ddb := by
  apply Checked.row row107dd7
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [11] none).writes s (((atFlags (condHolds 2) (setccR8Effect 0x107dd7 4 11)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [11] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107ddb : Checked layout p107ddb p107dde := by
  apply Checked.row row107ddb
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x107ddb 0 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [0] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dde : Checked layout p107dde p107de1 := by
  apply Checked.row row107dde
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0,2] none).writes s (((mulR64Effect 0x107dde 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [0,2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107de1 : Checked layout p107de1 p107de4 := by
  apply Checked.row row107de1
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((addR64R64Effect 0x107de1 0 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [0] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107de4 : Checked layout p107de4 p107de7 := by
  apply Checked.row row107de4
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [11] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x107de4 11 2)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [11] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107de7 : Checked layout p107de7 p107dea := by
  apply Checked.row row107de7
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x107de7 0 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [0] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107dea : Checked layout p107dea p107ded := by
  apply Checked.row row107dea
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0,2] none).writes s (((mulR64Effect 0x107dea 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0,2]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [0,2] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107ded : Checked layout p107ded p107df0 := by
  apply Checked.row row107ded
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x107ded 1 2) r).writes) := by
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

theorem block002 : Block layout 24 p107da2 p107df0 :=
  .cons checked_p107da2 ( .cons checked_p107da5 ( .cons checked_p107da8 ( .cons checked_p107dab ( .cons checked_p107daf ( .cons checked_p107db2 ( .cons checked_p107db5 ( .cons checked_p107db8 ( .cons checked_p107dbb ( .cons checked_p107dbe ( .cons checked_p107dc2 ( .cons checked_p107dc5 ( .cons checked_p107dc8 ( .cons checked_p107dcc ( .cons checked_p107dd0 ( .cons checked_p107dd3 ( .cons checked_p107dd7 ( .cons checked_p107ddb ( .cons checked_p107dde ( .cons checked_p107de1 ( .cons checked_p107de4 ( .cons checked_p107de7 ( .cons checked_p107dea ( .cons checked_p107ded (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
