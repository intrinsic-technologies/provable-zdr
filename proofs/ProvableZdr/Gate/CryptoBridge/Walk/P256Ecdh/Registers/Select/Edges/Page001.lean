-- Generated from the linked ECDH Select instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Rows.Page001

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

theorem checked_p1132b2 : Checked layout p1132b2 p1132b6 := by
  apply Checked.row row1132b2
  ·
    apply OperandAt.region .output 24 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 24#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 0 (.d8 0x18)) (0x1132b2 + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 24#64 := by
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 24#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,24,8⟩)).writes s (((movM64R64Effect 0x1132b2 6 (.base 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.output,24,8⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1132b6 : Checked layout p1132b6 p1132ba := by
  apply Checked.row row1132b6
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x1132b6 4 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [4] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem block001 : Block layout 2 p1132b2 p1132ba :=
  .cons checked_p1132b2 ( .cons checked_p1132b6 (.stop _))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
