-- Generated from the linked ECDH Convert instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Rows.Page000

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

theorem checked_p107d00 : Checked layout p107d00 p107d02 := by
  apply Checked.row row107d00
  ·
    apply OperandAt.region .stack 152 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 160#64 := old ((.reg 4),(.relative .stack 160)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.push : Address).eval r = Area.stack.base s + 152#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 160#64 := old ((.reg 4),(.relative .stack 160)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,152,8⟩)).writes s (((pushR64Effect 0x107d00 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 152))]) (c := (Changes.mk [4] (some ⟨.stack,152,8⟩))) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 160#64 := old ((.reg 4),(.relative .stack 160)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d02 : Checked layout p107d02 p107d04 := by
  apply Checked.row row107d02
  ·
    apply OperandAt.region .stack 144 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64 := old ((.reg 4),(.relative .stack 152)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.push : Address).eval r = Area.stack.base s + 144#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64 := old ((.reg 4),(.relative .stack 152)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,144,8⟩)).writes s (((pushR64Effect 0x107d02 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 144))]) (c := (Changes.mk [4] (some ⟨.stack,144,8⟩))) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64 := old ((.reg 4),(.relative .stack 152)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d04 : Checked layout p107d04 p107d06 := by
  apply Checked.row row107d04
  ·
    apply OperandAt.region .stack 136 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64 := old ((.reg 4),(.relative .stack 144)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.push : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64 := old ((.reg 4),(.relative .stack 144)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,136,8⟩)).writes s (((pushR64Effect 0x107d04 2 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 136))]) (c := (Changes.mk [4] (some ⟨.stack,136,8⟩))) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64 := old ((.reg 4),(.relative .stack 144)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d06 : Checked layout p107d06 p107d08 := by
  apply Checked.row row107d06
  ·
    apply OperandAt.region .stack 128 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 4),(.relative .stack 136)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.push : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 4),(.relative .stack 136)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,128,8⟩)).writes s (((pushR64Effect 0x107d06 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 128))]) (c := (Changes.mk [4] (some ⟨.stack,128,8⟩))) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 4),(.relative .stack 136)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d08 : Checked layout p107d08 p107d09 := by
  apply Checked.row row107d08
  ·
    apply OperandAt.region .stack 120 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64 := old ((.reg 4),(.relative .stack 128)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.push : Address).eval r = Area.stack.base s + 120#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64 := old ((.reg 4),(.relative .stack 128)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,120,8⟩)).writes s (((pushR64Effect 0x107d08 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 120))]) (c := (Changes.mk [4] (some ⟨.stack,120,8⟩))) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64 := old ((.reg 4),(.relative .stack 128)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d09 : Checked layout p107d09 p107d0c := by
  apply Checked.row row107d09
  ·
    apply OperandAt.region .input 0 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 6 .none) (0x107d09 + BitVec.ofNat 64 3)) : Address).eval r = Area.input.base s + 0#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x107d09 0 (.base 6 .none)) r).writes) := by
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

theorem checked_p107d0c : Checked layout p107d0c p107d0f := by
  apply Checked.row row107d0c
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [11] none).writes s (((movR64R64Effect 0x107d0c 11 0) r).writes) := by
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

theorem checked_p107d0f : Checked layout p107d0f p107d12 := by
  apply Checked.row row107d0f
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x107d0f 1 0) r).writes) := by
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

theorem checked_p107d12 : Checked layout p107d12 p107d16 := by
  apply Checked.row row107d12
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shlR64Effect 0x107d12 4 1 32) r).writes) := by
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

theorem checked_p107d16 : Checked layout p107d16 p107d20 := by
  apply Checked.row row107d16
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [14] none).writes s (((movR64Imm64Effect 0x107d16 14 0xffffffff00000001) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [14] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d20 : Checked layout p107d20 p107d23 := by
  apply Checked.row row107d20
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0,2] none).writes s (((mulR64Effect 0x107d20 14) r).writes) := by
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

theorem checked_p107d23 : Checked layout p107d23 p107d26 := by
  apply Checked.row row107d23
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [9] none).writes s (((movR64R64Effect 0x107d23 9 0) r).writes) := by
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

theorem checked_p107d26 : Checked layout p107d26 p107d29 := by
  apply Checked.row row107d26
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x107d26 3 2) r).writes) := by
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

theorem checked_p107d29 : Checked layout p107d29 p107d2d := by
  apply Checked.row row107d29
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [11] none).writes s (((shrR64Effect 0x107d29 4 11 32) r).writes) := by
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

theorem checked_p107d2d : Checked layout p107d2d p107d30 := by
  apply Checked.row row107d2d
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [13] none).writes s (((xorR32R32Effect 0x107d2d 3 13 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [13] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d30 : Checked layout p107d30 p107d34 := by
  apply Checked.row row107d30
  ·
    apply OperandAt.region .input 8 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 6 (.d8 0x8)) (0x107d30 + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 8#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((addR64M64Effect 0x107d30 1 (.base 6 (.d8 0x8))) r).writes) := by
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

theorem checked_p107d34 : Checked layout p107d34 p107d38 := by
  apply Checked.row row107d34
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [13] none).writes s (((atFlags (condHolds 2) (setccR8Effect 0x107d34 4 13)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [13] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d38 : Checked layout p107d38 p107d3f := by
  apply Checked.row row107d38
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [15] none).writes s (((movR64Imm32Effect 0x107d38 15 0xffffffff) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [15] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d3f : Checked layout p107d3f p107d42 := by
  apply Checked.row row107d3f
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x107d3f 0 1) r).writes) := by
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

theorem checked_p107d42 : Checked layout p107d42 p107d45 := by
  apply Checked.row row107d42
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0,2] none).writes s (((mulR64Effect 0x107d42 15) r).writes) := by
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

theorem checked_p107d45 : Checked layout p107d45 p107d48 := by
  apply Checked.row row107d45
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((addR64R64Effect 0x107d45 0 1) r).writes) := by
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

theorem checked_p107d48 : Checked layout p107d48 p107d4b := by
  apply Checked.row row107d48
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [13] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x107d48 13 2)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [13] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d4b : Checked layout p107d4b p107d51 := by
  apply Checked.row row107d4b
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [12] none).writes s (((movR32Imm32Effect 0x107d4b 6 12 0xffffffff) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [12] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107d51 : Checked layout p107d51 p107d54 := by
  apply Checked.row row107d51
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x107d51 0 1) r).writes) := by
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

theorem block000 : Block layout 24 p107d00 p107d54 :=
  .cons checked_p107d00 ( .cons checked_p107d02 ( .cons checked_p107d04 ( .cons checked_p107d06 ( .cons checked_p107d08 ( .cons checked_p107d09 ( .cons checked_p107d0c ( .cons checked_p107d0f ( .cons checked_p107d12 ( .cons checked_p107d16 ( .cons checked_p107d20 ( .cons checked_p107d23 ( .cons checked_p107d26 ( .cons checked_p107d29 ( .cons checked_p107d2d ( .cons checked_p107d30 ( .cons checked_p107d34 ( .cons checked_p107d38 ( .cons checked_p107d3f ( .cons checked_p107d42 ( .cons checked_p107d45 ( .cons checked_p107d48 ( .cons checked_p107d4b ( .cons checked_p107d51 (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
