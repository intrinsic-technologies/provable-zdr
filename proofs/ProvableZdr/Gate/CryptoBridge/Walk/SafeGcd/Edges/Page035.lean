-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page011
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page012

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1115de_111d1c : Checked Allowed p1115de_111d1c := by
  apply Checked.row row1115de
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((movR64R64Effect 0x1115de 7 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p1115e1_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 7),(.relative .stack 232))]) (c := (Changes.mk [7] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
        exact Eq.trans (show (t.GPR[gprIndex 7] : BitVec 64) = (r.GPR[gprIndex 4] : BitVec 64) from held.writes) vrsp
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115de_111d69 : Checked Allowed p1115de_111d69 := by
  apply Checked.row row1115de
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((movR64R64Effect 0x1115de 7 4) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p1115e1_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 7),(.relative .stack 232))]) (c := (Changes.mk [7] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
        exact Eq.trans (show (t.GPR[gprIndex 7] : BitVec 64) = (r.GPR[gprIndex 4] : BitVec 64) from held.writes) vrsp
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115e1_111d1c : Checked Allowed p1115e1_111d1c := by
  apply Checked.row row1115e1
  ·
    apply OperandAt.region .stack 224 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 224#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,224,8⟩)).writes s (((callEffect (fun _ => 0x111220) 0x1115e6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111220_111d1c_1115e6, ⟨points000,List.mem_of_getElem? (i := 0) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 224),(.literal 0x1115e6)),((.reg 4),(.relative .stack 224))]) (c := (Changes.mk [4] (some ⟨.stack,224,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 224#64) 64 = 0x1115e6
          have upd : memLoad t.external ((.push : Address).eval r) 64 = 0x1115e6 := held.writes.2
          rw [loc] at upd
          exact upd
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 224#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115e1_111d69 : Checked Allowed p1115e1_111d69 := by
  apply Checked.row row1115e1
  ·
    apply OperandAt.region .stack 224 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 224#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,224,8⟩)).writes s (((callEffect (fun _ => 0x111220) 0x1115e6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111220_111d69_1115e6, ⟨points000,List.mem_of_getElem? (i := 0) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 224),(.literal 0x1115e6)),((.reg 4),(.relative .stack 224))]) (c := (Changes.mk [4] (some ⟨.stack,224,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 224#64) 64 = 0x1115e6
          have upd : memLoad t.external ((.push : Address).eval r) 64 = 0x1115e6 := held.writes.2
          rw [loc] at upd
          exact upd
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 224#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115e6_111d1c : Checked Allowed p1115e6_111d1c := by
  apply Checked.row row1115e6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR32Imm32Effect 0x1115e6 5 0 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115eb_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115e6_111d69 : Checked Allowed p1115e6_111d69 := by
  apply Checked.row row1115e6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR32Imm32Effect 0x1115e6 5 0 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115eb_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115eb_111d1c : Checked Allowed p1115eb_111d1c := by
  apply Checked.row row1115eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR32R32Effect 0x1115eb 2 0 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115ed_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115eb_111d69 : Checked Allowed p1115eb_111d69 := by
  apply Checked.row row1115eb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((subR32R32Effect 0x1115eb 2 0 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115ed_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115ed_111d1c : Checked Allowed p1115ed_111d1c := by
  apply Checked.row row1115ed
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((cmpR32Imm8Effect 0x1115ed 3 0 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1115f0_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115ed_111d69 : Checked Allowed p1115ed_111d69 := by
  apply Checked.row row1115ed
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((cmpR32Imm8Effect 0x1115ed 3 0 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1115f0_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115f0_111d1c : Checked Allowed p1115f0_111d1c := by
  apply Checked.row row1115f0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1115f0 6 3 ((0x9c : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 3 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p111692_111d1c, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p1115f6_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115f0_111d69 : Checked Allowed p1115f0_111d69 := by
  apply Checked.row row1115f0
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1115f0 6 3 ((0x9c : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 3 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p111692_111d69, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p1115f6_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115f6_111d1c : Checked Allowed p1115f6_111d1c := by
  apply Checked.row row1115f6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((cmpR32Imm8Effect 0x1115f6 3 5 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1115f9_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115f6_111d69 : Checked Allowed p1115f6_111d69 := by
  apply Checked.row row1115f6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((cmpR32Imm8Effect 0x1115f6 3 5 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1115f9_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115f9_111d1c : Checked Allowed p1115f9_111d1c := by
  apply Checked.row row1115f9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1115f9 2 3 ((0x7f : BitVec 8).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 3 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p11167a_111d1c, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p1115fb_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115f9_111d69 : Checked Allowed p1115f9_111d69 := by
  apply Checked.row row1115f9
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1115f9 2 3 ((0x7f : BitVec 8).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 3 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p11167a_111d69, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p1115fb_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115fb_111d1c : Checked Allowed p1115fb_111d1c := by
  apply Checked.row row1115fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((testR32R32Effect 0x1115fb 2 5 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1115fd_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115fb_111d69 : Checked Allowed p1115fb_111d69 := by
  apply Checked.row row1115fb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((testR32R32Effect 0x1115fb 2 5 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    refine ⟨p1115fd_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115fd_111d1c : Checked Allowed p1115fd_111d1c := by
  apply Checked.row row1115fd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1115fd 6 4 ((0xa7 : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 4 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p1116aa_111d1c, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p111603_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115fd_111d69 : Checked Allowed p1115fd_111d69 := by
  apply Checked.row row1115fd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [] none).writes s (((jccEffect 0x1115fd 6 4 ((0xa7 : BitVec 32).signExtend 64)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide)
    by_cases flag : condHolds 4 (StatusFlags.ofRFLAGS r.RFLAGS) = true
    ·
      refine ⟨p1116aa_111d69, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]
    ·
      refine ⟨p111603_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
      ·
        exact held.rip.trans (by simp only [jccEffect,branchEffect,ite_eq_left,ite_eq_right,flag] <;> rfl)
      ·
        apply Facts.transfer (added := []) (c := (Changes.mk [] none)) pre held writes old
        · intro f h; cases h
        · decide
      · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111603_111d1c : Checked Allowed p111603_111d1c := by
  apply Checked.row row111603
  ·
    apply OperandAt.region .stack 232 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111603 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 232#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR64M64Effect 0x111603 2 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111607_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111603_111d69 : Checked Allowed p111603_111d69 := by
  apply Checked.row row111603
  ·
    apply OperandAt.region .stack 232 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 .none) (0x111603 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 232#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 0#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movR64M64Effect 0x111603 2 (.sib 4 none 0 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111607_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111607_111d1c : Checked Allowed p111607_111d1c := by
  apply Checked.row row111607
  ·
    apply OperandAt.region .stack 240 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x111607 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 240#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movR64M64Effect 0x111607 6 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11160c_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111607_111d69 : Checked Allowed p111607_111d69 := by
  apply Checked.row row111607
  ·
    apply OperandAt.region .stack 240 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x111607 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 240#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [6] none).writes s (((movR64M64Effect 0x111607 6 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p11160c_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11160c_111d1c : Checked Allowed p11160c_111d1c := by
  apply Checked.row row11160c
  ·
    apply OperandAt.region .stack 248 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x11160c + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 248#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [7] none).writes s (((movR64M64Effect 0x11160c 7 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111611_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11160c_111d69 : Checked Allowed p11160c_111d69 := by
  apply Checked.row row11160c
  ·
    apply OperandAt.region .stack 248 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x11160c + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 248#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [7] none).writes s (((movR64M64Effect 0x11160c 7 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111611_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [7] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111611_111d1c : Checked Allowed p111611_111d1c := by
  apply Checked.row row111611
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x18)) (0x111611 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [8] none).writes s (((movR64M64Effect 0x111611 8 (.sib 4 none 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111616_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111611_111d69 : Checked Allowed p111611_111d69 := by
  apply Checked.row row111611
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x18)) (0x111611 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [8] none).writes s (((movR64M64Effect 0x111611 8 (.sib 4 none 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111616_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111616_111d1c : Checked Allowed p111616_111d1c := by
  apply Checked.row row111616
  ·
    apply OperandAt.region .stack 264 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x111616 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 264#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [11] none).writes s (((movR64M64Effect 0x111616 11 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11161b_111d1c, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111616_111d69 : Checked Allowed p111616_111d69 := by
  apply Checked.row row111616
  ·
    apply OperandAt.region .stack 264 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x111616 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 264#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [11] none).writes s (((movR64M64Effect 0x111616 11 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p11161b_111d69, ⟨points035,List.mem_of_getElem? (i := 35) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11161b_111d1c : Checked Allowed p11161b_111d1c := by
  apply Checked.row row11161b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x11161b 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11161d_111d1c, ⟨points036,List.mem_of_getElem? (i := 36) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11161b_111d69 : Checked Allowed p11161b_111d69 := by
  apply Checked.row row11161b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x11161b 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11161d_111d69, ⟨points036,List.mem_of_getElem? (i := 36) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage035 : ∀ pt ∈ points035, Checked Allowed pt := by
  simp only [points035, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1115de_111d1c, checked_p1115de_111d69, checked_p1115e1_111d1c, checked_p1115e1_111d69, checked_p1115e6_111d1c, checked_p1115e6_111d69, checked_p1115eb_111d1c, checked_p1115eb_111d69, checked_p1115ed_111d1c, checked_p1115ed_111d69, checked_p1115f0_111d1c, checked_p1115f0_111d69, checked_p1115f6_111d1c, checked_p1115f6_111d69, checked_p1115f9_111d1c, checked_p1115f9_111d69, checked_p1115fb_111d1c, checked_p1115fb_111d69, checked_p1115fd_111d1c, checked_p1115fd_111d69, checked_p111603_111d1c, checked_p111603_111d69, checked_p111607_111d1c, checked_p111607_111d69, checked_p11160c_111d1c, checked_p11160c_111d69, checked_p111611_111d1c, checked_p111611_111d69, checked_p111616_111d1c, checked_p111616_111d69, checked_p11161b_111d1c, checked_p11161b_111d69⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
