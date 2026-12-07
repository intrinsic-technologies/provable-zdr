-- Generated from the linked ECDH Select instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Points
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Rows.Page000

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

theorem checked_p113260 : Checked layout p113260 p113264 := by
  apply Checked.row row113260
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [4] none).writes s (((subR64Imm8Effect 0x113260 4 0x1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 4),(.relative .stack 159))]) (c := (Changes.mk [4] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 159#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 1#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 160#64 := old ((.reg 4),(.relative .stack 160)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p113264 : Checked layout p113264 p113267 := by
  apply Checked.row row113264
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x113264 0 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := [((.reg 0),(.relative .output 0))]) (c := (Changes.mk [0] none)) held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64
        have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
        exact Eq.trans (show (t.GPR[gprIndex 0] : BitVec 64) = (r.GPR[gprIndex 7] : BitVec 64) from held.writes) vrdi
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p113267 : Checked layout p113267 p11326a := by
  apply Checked.row row113267
  ·
    apply OperandAt.region .input 0 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 6 .none) (0x113267 + BitVec.ofNat 64 3)) : Address).eval r = Area.input.base s + 0#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [7] none).writes s (((movR64M64Effect 0x113267 7 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [7] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p11326a : Checked layout p11326a p11326e := by
  apply Checked.row row11326a
  ·
    apply OperandAt.region .input 8 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 6 (.d8 0x8)) (0x11326a + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 8#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [8] none).writes s (((movR64M64Effect 0x11326a 8 (.base 6 (.d8 0x8))) r).writes) := by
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

theorem checked_p11326e : Checked layout p11326e p113272 := by
  apply Checked.row row11326e
  ·
    apply OperandAt.region .input 16 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 6 (.d8 0x10)) (0x11326e + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 16#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((movR64M64Effect 0x11326e 9 (.base 6 (.d8 0x10))) r).writes) := by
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

theorem checked_p113272 : Checked layout p113272 p113276 := by
  apply Checked.row row113272
  ·
    apply OperandAt.region .input 24 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x113272 + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 24#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movR64M64Effect 0x113272 6 (.base 6 (.d8 0x18))) r).writes) := by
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

theorem checked_p113276 : Checked layout p113276 p113279 := by
  apply Checked.row row113276
  ·
    apply OperandAt.region .stack 159 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 159#64 := old ((.reg 4),(.relative .stack 159)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x113276 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 159#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 159#64 := old ((.reg 4),(.relative .stack 159)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,159,1⟩)).writes s (((movM8R8Effect 0x113276 3 1 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] (some ⟨.stack,159,1⟩))) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p113279 : Checked layout p113279 p11327c := by
  apply Checked.row row113279
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x113279 1 4) r).writes) := by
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

theorem checked_p11327c : Checked layout p11327c p113280 := by
  apply Checked.row row11327c
  ·
    apply OperandAt.region .stack 159 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 159#64 := old ((.reg 4),(.relative .stack 159)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x11327c + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 159#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 159#64 := old ((.reg 4),(.relative .stack 159)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movzxR32M8Effect 0x11327c 4 1 (.sib 4 none 0 .none)) r).writes) := by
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

theorem checked_p113280 : Checked layout p113280 p113283 := by
  apply Checked.row row113280
  ·
    apply OperandAt.region .right 0 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 2 .none) (0x113280 + BitVec.ofNat 64 3)) : Address).eval r = Area.right.base s + 0#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [10] none).writes s (((movR64M64Effect 0x113280 10 (.base 2 .none)) r).writes) := by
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

theorem checked_p113283 : Checked layout p113283 p113287 := by
  apply Checked.row row113283
  ·
    apply OperandAt.region .right 8 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 2 (.d8 0x8)) (0x113283 + BitVec.ofNat 64 4)) : Address).eval r = Area.right.base s + 8#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [11] none).writes s (((movR64M64Effect 0x113283 11 (.base 2 (.d8 0x8))) r).writes) := by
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

theorem checked_p113287 : Checked layout p113287 p113289 := by
  apply Checked.row row113287
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [] none).writes s (((testR8R8Effect 0x113287 2 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p113289 : Checked layout p113289 p11328d := by
  apply Checked.row row113289
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [7] none).writes s (((atFlags (condHolds 5) (cmovR64R64Effect 0x113289 4 7 10)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [7] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p11328d : Checked layout p11328d p11328f := by
  apply Checked.row row11328d
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [] none).writes s (((testR8R8Effect 0x11328d 2 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p11328f : Checked layout p11328f p113293 := by
  apply Checked.row row11328f
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [8] none).writes s (((atFlags (condHolds 5) (cmovR64R64Effect 0x11328f 4 8 11)) r).writes) := by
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

theorem checked_p113293 : Checked layout p113293 p113297 := by
  apply Checked.row row113293
  ·
    apply OperandAt.region .right 16 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 2 (.d8 0x10)) (0x113293 + BitVec.ofNat 64 4)) : Address).eval r = Area.right.base s + 16#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [10] none).writes s (((movR64M64Effect 0x113293 10 (.base 2 (.d8 0x10))) r).writes) := by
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

theorem checked_p113297 : Checked layout p113297 p113299 := by
  apply Checked.row row113297
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [] none).writes s (((testR8R8Effect 0x113297 2 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p113299 : Checked layout p113299 p11329d := by
  apply Checked.row row113299
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [9] none).writes s (((atFlags (condHolds 5) (cmovR64R64Effect 0x113299 4 9 10)) r).writes) := by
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

theorem checked_p11329d : Checked layout p11329d p1132a1 := by
  apply Checked.row row11329d
  ·
    apply OperandAt.region .right 24 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 2 (.d8 0x18)) (0x11329d + BitVec.ofNat 64 4)) : Address).eval r = Area.right.base s + 24#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.right.base s + 0#64 := old ((.reg 2),(.relative .right 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR64M64Effect 0x11329d 2 (.base 2 (.d8 0x18))) r).writes) := by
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

theorem checked_p1132a1 : Checked layout p1132a1 p1132a3 := by
  apply Checked.row row1132a1
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [] none).writes s (((testR8R8Effect 0x1132a1 2 1 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply transferRegisters (added := []) (c := (Changes.mk [] none)) held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [InverseWalk.Flags.live]

theorem checked_p1132a3 : Checked layout p1132a3 p1132a7 := by
  apply Checked.row row1132a3
  ·
    exact .plain _
  · intro s r t old held
    have writes : (Changes.mk [6] none).writes s (((atFlags (condHolds 5) (cmovR64R64Effect 0x1132a3 4 6 2)) r).writes) := by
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

theorem checked_p1132a7 : Checked layout p1132a7 p1132aa := by
  apply Checked.row row1132a7
  ·
    apply OperandAt.region .output 0 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 0#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 0 .none) (0x1132a7 + BitVec.ofNat 64 3)) : Address).eval r = Area.output.base s + 0#64 := by
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 0#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,0,8⟩)).writes s (((movM64R64Effect 0x1132a7 7 (.base 0 .none)) r).writes) := by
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

theorem checked_p1132aa : Checked layout p1132aa p1132ae := by
  apply Checked.row row1132aa
  ·
    apply OperandAt.region .output 8 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 8#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 0 (.d8 0x8)) (0x1132aa + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 8#64 := by
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 8#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,8,8⟩)).writes s (((movM64R64Effect 0x1132aa 8 (.base 0 (.d8 0x8))) r).writes) := by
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

theorem checked_p1132ae : Checked layout p1132ae p1132b2 := by
  apply Checked.row row1132ae
  ·
    apply OperandAt.region .output 16 (by unfold Layout.Fits; decide) (by decide)
    · intro s r old
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 16#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t old held
    have loc : ((.operand (.base 0 (.d8 0x10)) (0x1132ae + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 16#64 := by
      have vrax : (r.GPR[gprIndex 0] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 0),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 0]) 16#64 = _
      rw [vrax]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,16,8⟩)).writes s (((movM64R64Effect 0x1132ae 9 (.base 0 (.d8 0x10))) r).writes) := by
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

theorem block000 : Block layout 24 p113260 p1132b2 :=
  .cons checked_p113260 ( .cons checked_p113264 ( .cons checked_p113267 ( .cons checked_p11326a ( .cons checked_p11326e ( .cons checked_p113272 ( .cons checked_p113276 ( .cons checked_p113279 ( .cons checked_p11327c ( .cons checked_p113280 ( .cons checked_p113283 ( .cons checked_p113287 ( .cons checked_p113289 ( .cons checked_p11328d ( .cons checked_p11328f ( .cons checked_p113293 ( .cons checked_p113297 ( .cons checked_p113299 ( .cons checked_p11329d ( .cons checked_p1132a1 ( .cons checked_p1132a3 ( .cons checked_p1132a7 ( .cons checked_p1132aa ( .cons checked_p1132ae (.stop _))))))))))))))))))))))))

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
