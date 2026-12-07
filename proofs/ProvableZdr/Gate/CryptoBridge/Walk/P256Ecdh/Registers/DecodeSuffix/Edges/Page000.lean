-- Generated from the linked ECDH DecodeSuffix instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodeSuffix.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodeSuffix.Rows.Page000

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address Window ScalarRow offsetAdd offsetSub)
open scoped InverseWalk
open Sec1.Coordinate (Area Facts Point Changes)

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

theorem checked_p112fab : Checked layout p112fab p112fae := by
  apply Checked.row row112fab
  ·
    apply OperandAt.region .output 0 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 0#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 3 .none) (0x112fab + BitVec.ofNat 64 3)) : Address).eval r = Area.output.base s + 0#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 0#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,0,8⟩)).writes s (((movM64R64Effect 0x112fab 13 (.base 3 .none)) r).writes) := by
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

theorem checked_p112fae : Checked layout p112fae p112fb2 := by
  apply Checked.row row112fae
  ·
    apply OperandAt.region .output 8 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 8#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 3 (.d8 0x8)) (0x112fae + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 8#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 8#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,8,8⟩)).writes s (((movM64R64Effect 0x112fae 12 (.base 3 (.d8 0x8))) r).writes) := by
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

theorem checked_p112fb2 : Checked layout p112fb2 p112fb6 := by
  apply Checked.row row112fb2
  ·
    apply OperandAt.region .output 16 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 16#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 3 (.d8 0x10)) (0x112fb2 + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 16#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 16#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,16,8⟩)).writes s (((movM64R64Effect 0x112fb2 15 (.base 3 (.d8 0x10))) r).writes) := by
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

theorem checked_p112fb6 : Checked layout p112fb6 p112fba := by
  apply Checked.row row112fb6
  ·
    apply OperandAt.region .output 24 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 24#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 3 (.d8 0x18)) (0x112fb6 + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 24#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 24#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,24,8⟩)).writes s (((movM64R64Effect 0x112fb6 14 (.base 3 (.d8 0x18))) r).writes) := by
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

theorem checked_p112fba : Checked layout p112fba p112fbd := by
  apply Checked.row row112fba
  ·
    apply OperandAt.region .output 32 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 32#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 3 (.d8 0x20)) (0x112fba + BitVec.ofNat 64 3)) : Address).eval r = Area.output.base s + 32#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 3),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 32#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,32,1⟩)).writes s (((movM8R8Effect 0x112fba 3 0 (.base 3 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.output,32,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p112fbd : Checked layout p112fbd p112fc0 := by
  apply Checked.row row112fbd
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x112fbd 0 3) r).writes) := by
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

theorem checked_p112fc0 : Checked layout p112fc0 p112fc4 := by
  apply Checked.row row112fc0
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x112fc0 4 0x10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 120))]) (c := (Changes.mk [4] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 16#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 104#64 := old ((.reg 4),(.relative .stack 104)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p112fc4 : Checked layout p112fc4 p112fc5 := by
  apply Checked.row row112fc4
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
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x112fc4 1 3) r).writes) := by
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

theorem checked_p112fc5 : Checked layout p112fc5 p112fc7 := by
  apply Checked.row row112fc5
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
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x112fc5 2 12) r).writes) := by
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

theorem checked_p112fc7 : Checked layout p112fc7 p112fc9 := by
  apply Checked.row row112fc7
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
    have writes : (Changes.mk [4,13] none).writes s (((popR64Effect 0x112fc7 2 13) r).writes) := by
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

theorem checked_p112fc9 : Checked layout p112fc9 p112fcb := by
  apply Checked.row row112fc9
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
    have writes : (Changes.mk [4,14] none).writes s (((popR64Effect 0x112fc9 2 14) r).writes) := by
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

theorem checked_p112fcb : Checked layout p112fcb p112fcd := by
  apply Checked.row row112fcb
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
    have writes : (Changes.mk [4,15] none).writes s (((popR64Effect 0x112fcb 2 15) r).writes) := by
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

theorem block000 : Block layout 12 p112fab p112fcd :=
  .cons checked_p112fab ( .cons checked_p112fae ( .cons checked_p112fb2 ( .cons checked_p112fb6 ( .cons checked_p112fba ( .cons checked_p112fbd ( .cons checked_p112fc0 ( .cons checked_p112fc4 ( .cons checked_p112fc5 ( .cons checked_p112fc7 ( .cons checked_p112fc9 ( .cons checked_p112fcb (.stop _))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.DecodeSuffix
