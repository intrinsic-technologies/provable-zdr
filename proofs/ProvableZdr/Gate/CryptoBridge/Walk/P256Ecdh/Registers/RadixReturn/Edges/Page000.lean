-- Generated from the linked ECDH RadixReturn instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixReturn.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixReturn.Rows.Page000

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

theorem checked_p10ba7f : Checked layout p10ba7f p10ba82 := by
  apply Checked.row row10ba7f
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x10ba7f 0 3) r).writes) := by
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

theorem checked_p10ba82 : Checked layout p10ba82 p10ba86 := by
  apply Checked.row row10ba82
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x10ba82 4 0x70) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 152))]) (c := (Changes.mk [4] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 112#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10ba86 : Checked layout p10ba86 p10ba87 := by
  apply Checked.row row10ba86
  ·
    apply OperandAt.region .stack 152 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64 := old ((.reg 4),(.relative .stack 152)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 152#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64 := old ((.reg 4),(.relative .stack 152)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x10ba86 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [4,3] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem block000 : Block layout 3 p10ba7f p10ba87 :=
  .cons checked_p10ba7f ( .cons checked_p10ba82 ( .cons checked_p10ba86 (.stop _)))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixReturn
