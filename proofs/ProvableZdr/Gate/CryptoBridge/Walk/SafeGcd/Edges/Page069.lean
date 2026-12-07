-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page041
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page042

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p112180 : Checked Allowed p112180 := by
  apply Checked.row row112180
  ·
    apply OperandAt.region .stack 696 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 696#64 := old ((.reg 4),(.relative .stack 696)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 696#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 696#64 := old ((.reg 4),(.relative .stack 696)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,5] none).writes s (((popR64Effect 0x112180 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,5]; decide)
    refine ⟨p112181, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 704))]) (c := (Changes.mk [4,5] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 704#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 696#64 := old ((.reg 4),(.relative .stack 696)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112181 : Checked Allowed p112181 := by
  apply Checked.row row112181
  ·
    apply OperandAt.region .stack 704 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 704#64 := old ((.reg 4),(.relative .stack 704)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro _ s r old
      have target : memLoad r.external (stackPtr r) 64 = (0x11411e : BitVec 64) := by
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 704#64 := old ((.reg 4),(.relative .stack 704)) (by decide)
        have w704 : memLoad r.external (Area.stack.base s + 704#64) 64 = 0x11411e := old ((.slot 704),(.literal 0x11411e)) (by decide)
        change memLoad r.external (stackPtr r) 64 = _
        rw [show stackPtr r = _ from vrsp]
        exact w704
      change (memLoad r.external (stackPtr r) 64).toNat < 2^32
      rw [target]; decide
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 704#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 704#64 := old ((.reg 4),(.relative .stack 704)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] none).writes s (((retEffect) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p11411e, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      apply held.rip.trans
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 704#64 := old ((.reg 4),(.relative .stack 704)) (by decide)
      have w704 : memLoad r.external (Area.stack.base s + 704#64) 64 = 0x11411e := old ((.slot 704),(.literal 0x11411e)) (by decide)
      change memLoad r.external (stackPtr r) 64 = _
      rw [show stackPtr r = _ from vrsp]
      exact w704
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 712))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 712#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 704#64 := old ((.reg 4),(.relative .stack 704)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126c0_11214f : Checked Allowed p1126c0_11214f := by
  apply Checked.row row1126c0
  ·
    apply OperandAt.region .stack 296 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 296#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,296,8⟩)).writes s (((pushR64Effect 0x1126c0 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1126c2_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 296))]) (c := (Changes.mk [4] (some ⟨.stack,296,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126c2_11214f : Checked Allowed p1126c2_11214f := by
  apply Checked.row row1126c2
  ·
    apply OperandAt.region .stack 288 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 288#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,288,8⟩)).writes s (((pushR64Effect 0x1126c2 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1126c4_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 288),(.relative .output 0)),((.reg 4),(.relative .stack 288))]) (c := (Changes.mk [4] (some ⟨.stack,288,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 288#64) 64 = Area.output.base s + 0#64
          have upd : memLoad t.external ((.push : Address).eval r) 64 = (r.GPR[gprIndex 14] : BitVec 64) := held.writes.2
          rw [loc] at upd
          have vr14 : (r.GPR[gprIndex 14] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 14),(.relative .output 0)) (by decide)
          exact upd.trans vr14
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126c4_11214f : Checked Allowed p1126c4_11214f := by
  apply Checked.row row1126c4
  ·
    apply OperandAt.region .stack 280 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 280#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,280,8⟩)).writes s (((pushR64Effect 0x1126c4 2 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1126c6_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 280))]) (c := (Changes.mk [4] (some ⟨.stack,280,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126c6_11214f : Checked Allowed p1126c6_11214f := by
  apply Checked.row row1126c6
  ·
    apply OperandAt.region .stack 272 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64 := old ((.reg 4),(.relative .stack 280)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 272#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64 := old ((.reg 4),(.relative .stack 280)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,272,8⟩)).writes s (((pushR64Effect 0x1126c6 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1126c8_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 272))]) (c := (Changes.mk [4] (some ⟨.stack,272,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64 := old ((.reg 4),(.relative .stack 280)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126c8_11214f : Checked Allowed p1126c8_11214f := by
  apply Checked.row row1126c8
  ·
    apply OperandAt.region .stack 264 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64 := old ((.reg 4),(.relative .stack 272)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 264#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64 := old ((.reg 4),(.relative .stack 272)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,264,8⟩)).writes s (((pushR64Effect 0x1126c8 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1126c9_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 264))]) (c := (Changes.mk [4] (some ⟨.stack,264,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64 := old ((.reg 4),(.relative .stack 272)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126c9_11214f : Checked Allowed p1126c9_11214f := by
  apply Checked.row row1126c9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((subR64Imm8Effect 0x1126c9 4 0x10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p1126cd_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 248))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 16#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126cd_11214f : Checked Allowed p1126cd_11214f := by
  apply Checked.row row1126cd
  ·
    apply OperandAt.region .stack 488 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x1126cd + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 488#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [10] none).writes s (((movR64M64Effect 0x1126cd 10 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [10]; decide)
    refine ⟨p1126d0_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [10] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126d0_11214f : Checked Allowed p1126d0_11214f := by
  apply Checked.row row1126d0
  ·
    apply OperandAt.region .stack 496 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x8)) (0x1126d0 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 496#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((movR64M64Effect 0x1126d0 9 (.base 6 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p1126d4_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126d4_11214f : Checked Allowed p1126d4_11214f := by
  apply Checked.row row1126d4
  ·
    apply OperandAt.region .stack 504 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x10)) (0x1126d4 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 504#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [8] none).writes s (((movR64M64Effect 0x1126d4 8 (.base 6 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p1126d8_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126d8_11214f : Checked Allowed p1126d8_11214f := by
  apply Checked.row row1126d8
  ·
    apply OperandAt.region .stack 512 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x1126d8 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 512#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x1126d8 0 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1126dc_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126dc_11214f : Checked Allowed p1126dc_11214f := by
  apply Checked.row row1126dc
  ·
    apply OperandAt.region .modulus 0 (by decide) (by decide)
    · intro s r old
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 0#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 1 .none) (0x1126dc + BitVec.ofNat 64 3)) : Address).eval r = Area.modulus.base s + 0#64 := by
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 0#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [3] none).writes s (((movR64M64Effect 0x1126dc 3 (.base 1 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1126df_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126df_11214f : Checked Allowed p1126df_11214f := by
  apply Checked.row row1126df
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((movR64R64Effect 0x1126df 11 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p1126e2_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126e2_11214f : Checked Allowed p1126e2_11214f := by
  apply Checked.row row1126e2
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((subR64R64Effect 0x1126e2 11 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p1126e5_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126e5_11214f : Checked Allowed p1126e5_11214f := by
  apply Checked.row row1126e5
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((notR64Effect 0x1126e5 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1126e8_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126e8_11214f : Checked Allowed p1126e8_11214f := by
  apply Checked.row row1126e8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((movR64R64Effect 0x1126e8 14 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p1126eb_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126eb_11214f : Checked Allowed p1126eb_11214f := by
  apply Checked.row row1126eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((andR64R64Effect 0x1126eb 14 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p1126ee_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126ee_11214f : Checked Allowed p1126ee_11214f := by
  apply Checked.row row1126ee
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((orR64R64Effect 0x1126ee 3 10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1126f1_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126f1_11214f : Checked Allowed p1126f1_11214f := by
  apply Checked.row row1126f1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((andR64R64Effect 0x1126f1 3 11) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1126f4_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126f4_11214f : Checked Allowed p1126f4_11214f := by
  apply Checked.row row1126f4
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((orR64R64Effect 0x1126f4 3 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1126f7_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126f7_11214f : Checked Allowed p1126f7_11214f := by
  apply Checked.row row1126f7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((shrR64Effect 0x1126f7 4 3 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1126fb_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126fb_11214f : Checked Allowed p1126fb_11214f := by
  apply Checked.row row1126fb
  ·
    apply OperandAt.region .stack 520 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 32#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x20)) (0x1126fb + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 520#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64 := old ((.reg 6),(.relative .stack 488)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 32#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((xorR8M8Effect 0x1126fb 3 2 (.base 6 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p1126fe_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1126fe_11214f : Checked Allowed p1126fe_11214f := by
  apply Checked.row row1126fe
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x1126fe + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,256,8⟩)).writes s (((movM64R64Effect 0x1126fe 3 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p112703_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,256,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112703_11214f : Checked Allowed p112703_11214f := by
  apply Checked.row row112703
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [12] none).writes s (((leaR64Effect 0x112703 12 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [12]; decide)
    refine ⟨p112708_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [12] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112708_11214f : Checked Allowed p112708_11214f := by
  apply Checked.row row112708
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((xorR32R32Effect 0x112708 3 14 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p11270b_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11270b_11214f : Checked Allowed p11270b_11214f := by
  apply Checked.row row11270b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((xorR32R32Effect 0x11270b 2 6 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11270d_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11270d_11214f : Checked Allowed p11270d_11214f := by
  apply Checked.row row11270d
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x11270d + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((subR64M64Effect 0x11270d 6 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p112712_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112712_11214f : Checked Allowed p112712_11214f := by
  apply Checked.row row112712
  ·
    apply OperandAt.region .modulus 8 (by decide) (by decide)
    · intro s r old
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 8#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 1 (.d8 0x8)) (0x112712 + BitVec.ofNat 64 4)) : Address).eval r = Area.modulus.base s + 8#64 := by
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 8#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [3] none).writes s (((movR64M64Effect 0x112712 3 (.base 1 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112716_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112716_11214f : Checked Allowed p112716_11214f := by
  apply Checked.row row112716
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x112716 15 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112719_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112719_11214f : Checked Allowed p112719_11214f := by
  apply Checked.row row112719
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((subR64R64Effect 0x112719 15 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p11271c_11214f, ⟨points069,List.mem_of_getElem? (i := 69) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11271c_11214f : Checked Allowed p11271c_11214f := by
  apply Checked.row row11271c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((sarR64Effect 0x11271c 4 6 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p112720_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage069 : ∀ pt ∈ points069, Checked Allowed pt := by
  simp only [points069, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p112180, checked_p112181, checked_p1126c0_11214f, checked_p1126c2_11214f, checked_p1126c4_11214f, checked_p1126c6_11214f, checked_p1126c8_11214f, checked_p1126c9_11214f, checked_p1126cd_11214f, checked_p1126d0_11214f, checked_p1126d4_11214f, checked_p1126d8_11214f, checked_p1126dc_11214f, checked_p1126df_11214f, checked_p1126e2_11214f, checked_p1126e5_11214f, checked_p1126e8_11214f, checked_p1126eb_11214f, checked_p1126ee_11214f, checked_p1126f1_11214f, checked_p1126f4_11214f, checked_p1126f7_11214f, checked_p1126fb_11214f, checked_p1126fe_11214f, checked_p112703_11214f, checked_p112708_11214f, checked_p11270b_11214f, checked_p11270d_11214f, checked_p112712_11214f, checked_p112716_11214f, checked_p112719_11214f, checked_p11271c_11214f⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
