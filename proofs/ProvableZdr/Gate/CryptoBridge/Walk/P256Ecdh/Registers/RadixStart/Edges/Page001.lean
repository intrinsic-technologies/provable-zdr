-- Generated from the linked ECDH RadixStart instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Rows.Page001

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

theorem checked_p112ec1_10b77f : Checked layout p112ec1_10b77f p112ec5_10b77f := by
  apply Checked.row row112ec1
  ·
    apply OperandAt.region .stack 128 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 0),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 8#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 0 (.d8 0x8)) (0x112ec1 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 128#64 := by
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 0),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 8#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,128,8⟩)).writes s (((movM64R64Effect 0x112ec1 2 (.base 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,128,8⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p112ec5_10b77f : Checked layout p112ec5_10b77f p112ec9_10b77f := by
  apply Checked.row row112ec5
  ·
    apply OperandAt.region .stack 136 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 0),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 16#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 0 (.d8 0x10)) (0x112ec5 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 136#64 := by
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 0),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 16#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,136,8⟩)).writes s (((movM64R64Effect 0x112ec5 7 (.base 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,136,8⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p112ec9_10b77f : Checked layout p112ec9_10b77f p112ecd_10b77f := by
  apply Checked.row row112ec9
  ·
    apply OperandAt.region .stack 144 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 0),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 24#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 0 (.d8 0x18)) (0x112ec9 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 144#64 := by
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.stack.base s + 120#64 := old ((.reg 0),(.relative .stack 120)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 24#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,144,8⟩)).writes s (((movM64R64Effect 0x112ec9 6 (.base 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,144,8⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p112ecd_10b77f : Checked layout p112ecd_10b77f p10b77f := by
  apply Checked.row row112ecd
  ·
    apply OperandAt.region .stack 32 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 32#64 := old ((.reg 4),(.relative .stack 32)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro _ s r old
      have target : memLoad r.external (stackPtr r) 64 = (0x10b77f : BitVec 64) := by
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 32#64 := old ((.reg 4),(.relative .stack 32)) (by decide)
        have w32 : memLoad r.external (Area.stack.base s + 32#64) 64 = 0x10b77f := old ((.slot 32),(.literal 0x10b77f)) (by decide)
        change memLoad r.external (stackPtr r) 64 = _
        rw [show stackPtr r = _ from vrsp]
        exact w32
      change (memLoad r.external (stackPtr r) 64).toNat < 2^32
      rw [target]; decide
  · intro s r t old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 32#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 32#64 := old ((.reg 4),(.relative .stack 32)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] none).writes s (((retEffect) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      apply held.rip.trans
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 32#64 := old ((.reg 4),(.relative .stack 32)) (by decide)
      have w32 : memLoad r.external (Area.stack.base s + 32#64) 64 = 0x10b77f := old ((.slot 32),(.literal 0x10b77f)) (by decide)
      change memLoad r.external (stackPtr r) 64 = _
      rw [show stackPtr r = _ from vrsp]
      exact w32
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 40))]) (c := (Changes.mk [4] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 32#64 := old ((.reg 4),(.relative .stack 32)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b77f : Checked layout p10b77f p10b784 := by
  apply Checked.row row10b77f
  ·
    apply OperandAt.region .stack 151 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 111#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x6f)) (0x10b77f + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 151#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 111#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b77f 5 1 (.sib 4 none 0 (.d8 0x6f))) r).writes) := by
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

theorem checked_p10b784 : Checked layout p10b784 p10b786 := by
  apply Checked.row row10b784
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR32R32Effect 0x10b784 2 0 1) r).writes) := by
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

theorem checked_p10b786 : Checked layout p10b786 p10b788 := by
  apply Checked.row row10b786
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((andAlImm8Effect 0x10b786 0xf) r).writes) := by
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

theorem checked_p10b788 : Checked layout p10b788 p10b78c := by
  apply Checked.row row10b788
  ·
    apply OperandAt.region .stack 48 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x10b788 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 48#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,48,1⟩)).writes s (((movM8R8Effect 0x10b788 4 0 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,48,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b78c : Checked layout p10b78c p10b78f := by
  apply Checked.row row10b78c
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b78c 3 1 4) r).writes) := by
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

theorem checked_p10b78f : Checked layout p10b78f p10b793 := by
  apply Checked.row row10b78f
  ·
    apply OperandAt.region .stack 49 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 9#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x9)) (0x10b78f + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 49#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 9#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,49,1⟩)).writes s (((movM8R8Effect 0x10b78f 4 1 (.sib 4 none 0 (.d8 0x9))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,49,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b793 : Checked layout p10b793 p10b798 := by
  apply Checked.row row10b793
  ·
    apply OperandAt.region .stack 150 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 110#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x6e)) (0x10b793 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 150#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 110#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b793 5 1 (.sib 4 none 0 (.d8 0x6e))) r).writes) := by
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

theorem checked_p10b798 : Checked layout p10b798 p10b79a := by
  apply Checked.row row10b798
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b798 2 2 1) r).writes) := by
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

theorem checked_p10b79a : Checked layout p10b79a p10b79d := by
  apply Checked.row row10b79a
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b79a 3 2 0xf) r).writes) := by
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

theorem checked_p10b79d : Checked layout p10b79d p10b7a1 := by
  apply Checked.row row10b79d
  ·
    apply OperandAt.region .stack 50 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 10#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xa)) (0x10b79d + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 50#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 10#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,50,1⟩)).writes s (((movM8R8Effect 0x10b79d 4 2 (.sib 4 none 0 (.d8 0xa))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,50,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b7a1 : Checked layout p10b7a1 p10b7a4 := by
  apply Checked.row row10b7a1
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b7a1 3 1 4) r).writes) := by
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

theorem checked_p10b7a4 : Checked layout p10b7a4 p10b7a8 := by
  apply Checked.row row10b7a4
  ·
    apply OperandAt.region .stack 51 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 11#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xb)) (0x10b7a4 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 51#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 11#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,51,1⟩)).writes s (((movM8R8Effect 0x10b7a4 4 1 (.sib 4 none 0 (.d8 0xb))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,51,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b7a8 : Checked layout p10b7a8 p10b7ad := by
  apply Checked.row row10b7a8
  ·
    apply OperandAt.region .stack 149 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 109#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x6d)) (0x10b7a8 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 149#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 109#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b7a8 5 1 (.sib 4 none 0 (.d8 0x6d))) r).writes) := by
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

theorem checked_p10b7ad : Checked layout p10b7ad p10b7af := by
  apply Checked.row row10b7ad
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b7ad 2 2 1) r).writes) := by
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

theorem checked_p10b7af : Checked layout p10b7af p10b7b2 := by
  apply Checked.row row10b7af
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((andR8Imm8Effect 0x10b7af 3 2 0xf) r).writes) := by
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

theorem checked_p10b7b2 : Checked layout p10b7b2 p10b7b6 := by
  apply Checked.row row10b7b2
  ·
    apply OperandAt.region .stack 52 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 12#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xc)) (0x10b7b2 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 52#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 12#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,52,1⟩)).writes s (((movM8R8Effect 0x10b7b2 4 2 (.sib 4 none 0 (.d8 0xc))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,52,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b7b6 : Checked layout p10b7b6 p10b7b9 := by
  apply Checked.row row10b7b6
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((shrR8Effect 0x10b7b6 3 1 4) r).writes) := by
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

theorem checked_p10b7b9 : Checked layout p10b7b9 p10b7bd := by
  apply Checked.row row10b7b9
  ·
    apply OperandAt.region .stack 53 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 13#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0xd)) (0x10b7b9 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 53#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 13#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,53,1⟩)).writes s (((movM8R8Effect 0x10b7b9 4 1 (.sib 4 none 0 (.d8 0xd))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,53,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p10b7bd : Checked layout p10b7bd p10b7c2 := by
  apply Checked.row row10b7bd
  ·
    apply OperandAt.region .stack 148 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 108#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x6c)) (0x10b7bd + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 148#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 40#64 := old ((.reg 4),(.relative .stack 40)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 108#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x10b7bd 5 1 (.sib 4 none 0 (.d8 0x6c))) r).writes) := by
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

theorem checked_p10b7c2 : Checked layout p10b7c2 p10b7c4 := by
  apply Checked.row row10b7c2
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [2] none).writes s (((movR32R32Effect 0x10b7c2 2 2 1) r).writes) := by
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

theorem block001 : Block layout 24 p112ec1_10b77f p10b7c4 :=
  .cons checked_p112ec1_10b77f ( .cons checked_p112ec5_10b77f ( .cons checked_p112ec9_10b77f ( .cons checked_p112ecd_10b77f ( .cons checked_p10b77f ( .cons checked_p10b784 ( .cons checked_p10b786 ( .cons checked_p10b788 ( .cons checked_p10b78c ( .cons checked_p10b78f ( .cons checked_p10b793 ( .cons checked_p10b798 ( .cons checked_p10b79a ( .cons checked_p10b79d ( .cons checked_p10b7a1 ( .cons checked_p10b7a4 ( .cons checked_p10b7a8 ( .cons checked_p10b7ad ( .cons checked_p10b7af ( .cons checked_p10b7b2 ( .cons checked_p10b7b6 ( .cons checked_p10b7b9 ( .cons checked_p10b7bd ( .cons checked_p10b7c2 (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixStart
