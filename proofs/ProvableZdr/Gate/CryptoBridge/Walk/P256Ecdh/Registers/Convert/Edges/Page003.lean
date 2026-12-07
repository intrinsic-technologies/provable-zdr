-- Generated from the linked ECDH Convert instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Convert.Rows.Page003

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

theorem checked_p107df0 : Checked layout p107df0 p107df3 := by
  apply Checked.row row107df0
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [6] none).writes s (((movR64R64Effect 0x107df0 6 0) r).writes) := by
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

theorem checked_p107df3 : Checked layout p107df3 p107df6 := by
  apply Checked.row row107df3
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [6] none).writes s (((addR64R64Effect 0x107df3 6 3) r).writes) := by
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

theorem checked_p107df6 : Checked layout p107df6 p107dfa := by
  apply Checked.row row107df6
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107df6 1 0x0)) r).writes) := by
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

theorem checked_p107dfa : Checked layout p107dfa p107dfd := by
  apply Checked.row row107dfa
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x107dfa 0 9) r).writes) := by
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

theorem checked_p107dfd : Checked layout p107dfd p107e00 := by
  apply Checked.row row107dfd
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0,2] none).writes s (((mulR64Effect 0x107dfd 14) r).writes) := by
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

theorem checked_p107e00 : Checked layout p107e00 p107e03 := by
  apply Checked.row row107e00
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((addR64R64Effect 0x107e00 0 10) r).writes) := by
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

theorem checked_p107e03 : Checked layout p107e03 p107e07 := by
  apply Checked.row row107e03
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e03 2 0x0)) r).writes) := by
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

theorem checked_p107e07 : Checked layout p107e07 p107e0a := by
  apply Checked.row row107e07
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [6] none).writes s (((addR64R64Effect 0x107e07 6 11) r).writes) := by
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

theorem checked_p107e0a : Checked layout p107e0a p107e0d := by
  apply Checked.row row107e0a
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((atFlags StatusFlags.CF (adcR64R64Effect 0x107e0a 1 8)) r).writes) := by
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

theorem checked_p107e0d : Checked layout p107e0d p107e11 := by
  apply Checked.row row107e0d
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e0d 0 0x0)) r).writes) := by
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

theorem checked_p107e11 : Checked layout p107e11 p107e15 := by
  apply Checked.row row107e11
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((atFlags StatusFlags.CF (adcR64Imm8Effect 0x107e11 2 0x0)) r).writes) := by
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

theorem checked_p107e15 : Checked layout p107e15 p107e18 := by
  apply Checked.row row107e15
  ·
    apply OperandAt.region .output 0 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 7 .none) (0x107e15 + BitVec.ofNat 64 3)) : Address).eval r = Area.output.base s + 0#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,0,8⟩)).writes s (((movM64R64Effect 0x107e15 6 (.base 7 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.output,0,8⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107e18 : Checked layout p107e18 p107e1c := by
  apply Checked.row row107e18
  ·
    apply OperandAt.region .output 8 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 7 (.d8 0x8)) (0x107e18 + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 8#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,8,8⟩)).writes s (((movM64R64Effect 0x107e18 1 (.base 7 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.output,8,8⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107e1c : Checked layout p107e1c p107e20 := by
  apply Checked.row row107e1c
  ·
    apply OperandAt.region .output 16 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 7 (.d8 0x10)) (0x107e1c + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 16#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,16,8⟩)).writes s (((movM64R64Effect 0x107e1c 0 (.base 7 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.output,16,8⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107e20 : Checked layout p107e20 p107e24 := by
  apply Checked.row row107e20
  ·
    apply OperandAt.region .output 24 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 7 (.d8 0x18)) (0x107e20 + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 24#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,24,8⟩)).writes s (((movM64R64Effect 0x107e20 2 (.base 7 (.d8 0x18))) r).writes) := by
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

theorem checked_p107e24 : Checked layout p107e24 p107e27 := by
  apply Checked.row row107e24
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x107e24 0 7) r).writes) := by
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

theorem checked_p107e27 : Checked layout p107e27 p107e28 := by
  apply Checked.row row107e27
  ·
    apply OperandAt.region .stack 120 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 120#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x107e27 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 128))]) (c := (Changes.mk [4,3] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 4),(.relative .stack 120)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107e28 : Checked layout p107e28 p107e2a := by
  apply Checked.row row107e28
  ·
    apply OperandAt.region .stack 128 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64 := old ((.reg 4),(.relative .stack 128)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 128#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64 := old ((.reg 4),(.relative .stack 128)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x107e28 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,12]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 136))]) (c := (Changes.mk [4,12] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 128#64 := old ((.reg 4),(.relative .stack 128)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107e2a : Checked layout p107e2a p107e2c := by
  apply Checked.row row107e2a
  ·
    apply OperandAt.region .stack 136 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 4),(.relative .stack 136)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 136#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 4),(.relative .stack 136)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,13] none).writes s (((popR64Effect 0x107e2a 2 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,13]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 144))]) (c := (Changes.mk [4,13] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 4),(.relative .stack 136)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107e2c : Checked layout p107e2c p107e2e := by
  apply Checked.row row107e2c
  ·
    apply OperandAt.region .stack 144 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64 := old ((.reg 4),(.relative .stack 144)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 144#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64 := old ((.reg 4),(.relative .stack 144)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,14] none).writes s (((popR64Effect 0x107e2c 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,14]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 152))]) (c := (Changes.mk [4,14] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 152#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 144#64 := old ((.reg 4),(.relative .stack 144)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p107e2e : Checked layout p107e2e p107e30 := by
  apply Checked.row row107e2e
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
    have writes : (Changes.mk [4,15] none).writes s (((popR64Effect 0x107e2e 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,15]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [4,15] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem block003 : Block layout 21 p107df0 p107e30 :=
  .cons checked_p107df0 ( .cons checked_p107df3 ( .cons checked_p107df6 ( .cons checked_p107dfa ( .cons checked_p107dfd ( .cons checked_p107e00 ( .cons checked_p107e03 ( .cons checked_p107e07 ( .cons checked_p107e0a ( .cons checked_p107e0d ( .cons checked_p107e11 ( .cons checked_p107e15 ( .cons checked_p107e18 ( .cons checked_p107e1c ( .cons checked_p107e20 ( .cons checked_p107e24 ( .cons checked_p107e27 ( .cons checked_p107e28 ( .cons checked_p107e2a ( .cons checked_p107e2c ( .cons checked_p107e2e (.stop _)))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
