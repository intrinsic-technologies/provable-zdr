-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page013
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page014

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111679_111d1c : Checked Allowed p111679_111d1c := by
  apply Checked.row row111679
  ·
    apply OperandAt.region .stack 304 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro _ s r old
      have target : memLoad r.external (stackPtr r) 64 = (0x111d1c : BitVec 64) := by
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
        have w304 : memLoad r.external (Area.stack.base s + 304#64) 64 = 0x111d1c := old ((.slot 304),(.literal 0x111d1c)) (by decide)
        change memLoad r.external (stackPtr r) 64 = _
        rw [show stackPtr r = _ from vrsp]
        exact w304
      change (memLoad r.external (stackPtr r) 64).toNat < 2^32
      rw [target]; decide
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 304#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] none).writes s (((retEffect) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p111d1c, ⟨points061,List.mem_of_getElem? (i := 61) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      apply held.rip.trans
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      have w304 : memLoad r.external (Area.stack.base s + 304#64) 64 = 0x111d1c := old ((.slot 304),(.literal 0x111d1c)) (by decide)
      change memLoad r.external (stackPtr r) 64 = _
      rw [show stackPtr r = _ from vrsp]
      exact w304
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 312))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111679_111d69 : Checked Allowed p111679_111d69 := by
  apply Checked.row row111679
  ·
    apply OperandAt.region .stack 304 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro _ s r old
      have target : memLoad r.external (stackPtr r) 64 = (0x111d69 : BitVec 64) := by
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
        have w304 : memLoad r.external (Area.stack.base s + 304#64) 64 = 0x111d69 := old ((.slot 304),(.literal 0x111d69)) (by decide)
        change memLoad r.external (stackPtr r) 64 = _
        rw [show stackPtr r = _ from vrsp]
        exact w304
      change (memLoad r.external (stackPtr r) 64).toNat < 2^32
      rw [target]; decide
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 304#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] none).writes s (((retEffect) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p111d69, ⟨points061,List.mem_of_getElem? (i := 61) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      apply held.rip.trans
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      have w304 : memLoad r.external (Area.stack.base s + 304#64) 64 = 0x111d69 := old ((.slot 304),(.literal 0x111d69)) (by decide)
      change memLoad r.external (stackPtr r) 64 = _
      rw [show stackPtr r = _ from vrsp]
      exact w304
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 312))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11167a_111d1c : Checked Allowed p11167a_111d1c := by
  apply Checked.row row11167a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR32Imm32Effect 0x11167a 5 6 0x1b) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11167f_111d1c, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11167a_111d69 : Checked Allowed p11167a_111d69 := by
  apply Checked.row row11167a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR32Imm32Effect 0x11167a 5 6 0x1b) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11167f_111d69, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11167f_111d1c : Checked Allowed p11167f_111d1c := .panic (by decide)

theorem checked_p11167f_111d69 : Checked Allowed p11167f_111d69 := .panic (by decide)

theorem checked_p111692_111d1c : Checked Allowed p111692_111d1c := by
  apply Checked.row row111692
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR32Imm32Effect 0x111692 5 6 0x1b) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111697_111d1c, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111692_111d69 : Checked Allowed p111692_111d69 := by
  apply Checked.row row111692
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((movR32Imm32Effect 0x111692 5 6 0x1b) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111697_111d69, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111697_111d1c : Checked Allowed p111697_111d1c := .panic (by decide)

theorem checked_p111697_111d69 : Checked Allowed p111697_111d69 := .panic (by decide)

theorem checked_p1116aa_111d1c : Checked Allowed p1116aa_111d1c := by
  apply Checked.row row1116aa
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((movR32Imm32Effect 0x1116aa 5 7 0x4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p1116af_111d1c, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116aa_111d69 : Checked Allowed p1116aa_111d69 := by
  apply Checked.row row1116aa
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((movR32Imm32Effect 0x1116aa 5 7 0x4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p1116af_111d69, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116af_111d1c : Checked Allowed p1116af_111d1c := .panic (by decide)

theorem checked_p1116af_111d69 : Checked Allowed p1116af_111d69 := .panic (by decide)

theorem checked_p1116c0_111e2e : Checked Allowed p1116c0_111e2e := by
  apply Checked.row row1116c0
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
    have writes : (Changes.mk [4] (some ⟨.stack,280,8⟩)).writes s (((pushR64Effect 0x1116c0 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c1_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p1116c0_111e7a : Checked Allowed p1116c0_111e7a := by
  apply Checked.row row1116c0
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
    have writes : (Changes.mk [4] (some ⟨.stack,280,8⟩)).writes s (((pushR64Effect 0x1116c0 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c1_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p1116c1_111e2e : Checked Allowed p1116c1_111e2e := by
  apply Checked.row row1116c1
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
    have writes : (Changes.mk [4] (some ⟨.stack,272,8⟩)).writes s (((pushR64Effect 0x1116c1 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c3_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p1116c1_111e7a : Checked Allowed p1116c1_111e7a := by
  apply Checked.row row1116c1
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
    have writes : (Changes.mk [4] (some ⟨.stack,272,8⟩)).writes s (((pushR64Effect 0x1116c1 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c3_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p1116c3_111e2e : Checked Allowed p1116c3_111e2e := by
  apply Checked.row row1116c3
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
    have writes : (Changes.mk [4] (some ⟨.stack,264,8⟩)).writes s (((pushR64Effect 0x1116c3 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c5_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p1116c3_111e7a : Checked Allowed p1116c3_111e7a := by
  apply Checked.row row1116c3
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
    have writes : (Changes.mk [4] (some ⟨.stack,264,8⟩)).writes s (((pushR64Effect 0x1116c3 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c5_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p1116c5_111e2e : Checked Allowed p1116c5_111e2e := by
  apply Checked.row row1116c5
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,256,8⟩)).writes s (((pushR64Effect 0x1116c5 2 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c7_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 256),(.relative .stack 320)),((.reg 4),(.relative .stack 256))]) (c := (Changes.mk [4] (some ⟨.stack,256,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 256#64) 64 = Area.stack.base s + 320#64
          have upd : memLoad t.external ((.push : Address).eval r) 64 = (r.GPR[gprIndex 13] : BitVec 64) := held.writes.2
          rw [loc] at upd
          have vr13 : (r.GPR[gprIndex 13] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 13),(.relative .stack 320)) (by decide)
          exact upd.trans vr13
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116c5_111e7a : Checked Allowed p1116c5_111e7a := by
  apply Checked.row row1116c5
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,256,8⟩)).writes s (((pushR64Effect 0x1116c5 2 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c7_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 256),(.relative .stack 320)),((.reg 4),(.relative .stack 256))]) (c := (Changes.mk [4] (some ⟨.stack,256,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 256#64) 64 = Area.stack.base s + 320#64
          have upd : memLoad t.external ((.push : Address).eval r) 64 = (r.GPR[gprIndex 13] : BitVec 64) := held.writes.2
          rw [loc] at upd
          have vr13 : (r.GPR[gprIndex 13] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 13),(.relative .stack 320)) (by decide)
          exact upd.trans vr13
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116c7_111e2e : Checked Allowed p1116c7_111e2e := by
  apply Checked.row row1116c7
  ·
    apply OperandAt.region .stack 248 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64 := old ((.reg 4),(.relative .stack 256)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 248#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64 := old ((.reg 4),(.relative .stack 256)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,248,8⟩)).writes s (((pushR64Effect 0x1116c7 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c9_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 248))]) (c := (Changes.mk [4] (some ⟨.stack,248,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64 := old ((.reg 4),(.relative .stack 256)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116c7_111e7a : Checked Allowed p1116c7_111e7a := by
  apply Checked.row row1116c7
  ·
    apply OperandAt.region .stack 248 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64 := old ((.reg 4),(.relative .stack 256)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 248#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64 := old ((.reg 4),(.relative .stack 256)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,248,8⟩)).writes s (((pushR64Effect 0x1116c7 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c9_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 248))]) (c := (Changes.mk [4] (some ⟨.stack,248,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 256#64 := old ((.reg 4),(.relative .stack 256)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116c9_111e2e : Checked Allowed p1116c9_111e2e := by
  apply Checked.row row1116c9
  ·
    apply OperandAt.region .stack 240 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 240#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,240,8⟩)).writes s (((pushR64Effect 0x1116c9 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116ca_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 240),(.relative .modulus 0)),((.reg 4),(.relative .stack 240))]) (c := (Changes.mk [4] (some ⟨.stack,240,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 240#64) 64 = Area.modulus.base s + 0#64
          have upd : memLoad t.external ((.push : Address).eval r) 64 = (r.GPR[gprIndex 3] : BitVec 64) := held.writes.2
          rw [loc] at upd
          have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 3),(.relative .modulus 0)) (by decide)
          exact upd.trans vrbx
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 240#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116c9_111e7a : Checked Allowed p1116c9_111e7a := by
  apply Checked.row row1116c9
  ·
    apply OperandAt.region .stack 240 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 240#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,240,8⟩)).writes s (((pushR64Effect 0x1116c9 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116ca_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 240))]) (c := (Changes.mk [4] (some ⟨.stack,240,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 240#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116ca_111e2e : Checked Allowed p1116ca_111e2e := by
  apply Checked.row row1116ca
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((subR64Imm8Effect 0x1116ca 4 0x78) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p1116ce_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 120))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 120#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 240#64 := old ((.reg 4),(.relative .stack 240)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116ca_111e7a : Checked Allowed p1116ca_111e7a := by
  apply Checked.row row1116ca
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((subR64Imm8Effect 0x1116ca 4 0x78) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p1116ce_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 120))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 120#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 120#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 240#64 := old ((.reg 4),(.relative .stack 240)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116ce_111e2e : Checked Allowed p1116ce_111e2e := by
  apply Checked.row row1116ce
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR32R32Effect 0x1116ce 3 5 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p1116d1_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116ce_111e7a : Checked Allowed p1116ce_111e7a := by
  apply Checked.row row1116ce
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [5] none).writes s (((movR32R32Effect 0x1116ce 3 5 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [5]; decide)
    refine ⟨p1116d1_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [5] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116d1_111e2e : Checked Allowed p1116d1_111e2e := by
  apply Checked.row row1116d1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x1116d1 3 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1116d4_111e2e, ⟨points039,List.mem_of_getElem? (i := 39) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 3),(.relative .stack 320))]) (c := (Changes.mk [3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64
        have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 7),(.relative .stack 320)) (by decide)
        exact Eq.trans (show (t.GPR[gprIndex 3] : BitVec 64) = (r.GPR[gprIndex 7] : BitVec 64) from held.writes) vrdi
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1116d1_111e7a : Checked Allowed p1116d1_111e7a := by
  apply Checked.row row1116d1
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((movR64R64Effect 0x1116d1 3 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p1116d4_111e7a, ⟨points039,List.mem_of_getElem? (i := 39) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 3),(.relative .stack 360))]) (c := (Changes.mk [3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64
        have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 7),(.relative .stack 360)) (by decide)
        exact Eq.trans (show (t.GPR[gprIndex 3] : BitVec 64) = (r.GPR[gprIndex 7] : BitVec 64) from held.writes) vrdi
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage038 : ∀ pt ∈ points038, Checked Allowed pt := by
  simp only [points038, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111679_111d1c, checked_p111679_111d69, checked_p11167a_111d1c, checked_p11167a_111d69, checked_p11167f_111d1c, checked_p11167f_111d69, checked_p111692_111d1c, checked_p111692_111d69, checked_p111697_111d1c, checked_p111697_111d69, checked_p1116aa_111d1c, checked_p1116aa_111d69, checked_p1116af_111d1c, checked_p1116af_111d69, checked_p1116c0_111e2e, checked_p1116c0_111e7a, checked_p1116c1_111e2e, checked_p1116c1_111e7a, checked_p1116c3_111e2e, checked_p1116c3_111e7a, checked_p1116c5_111e2e, checked_p1116c5_111e7a, checked_p1116c7_111e2e, checked_p1116c7_111e7a, checked_p1116c9_111e2e, checked_p1116c9_111e7a, checked_p1116ca_111e2e, checked_p1116ca_111e7a, checked_p1116ce_111e2e, checked_p1116ce_111e7a, checked_p1116d1_111e2e, checked_p1116d1_111e7a⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
