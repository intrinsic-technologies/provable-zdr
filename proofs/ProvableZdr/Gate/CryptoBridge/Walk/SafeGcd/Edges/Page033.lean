-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page011

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1115ab_111d1c_1115e6 : Checked Allowed p1115ab_111d1c_1115e6 := by
  apply Checked.row row1115ab
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x18)) (0x1115ab + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,256,8⟩)).writes s (((movM64R64Effect 0x1115ab 9 (.base 7 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115af_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,256,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115ab_111d69_1115e6 : Checked Allowed p1115ab_111d69_1115e6 := by
  apply Checked.row row1115ab
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x18)) (0x1115ab + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,256,8⟩)).writes s (((movM64R64Effect 0x1115ab 9 (.base 7 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115af_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,256,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115ab_111e2e_1116de : Checked Allowed p1115ab_111e2e_1116de := by
  apply Checked.row row1115ab
  ·
    apply OperandAt.region .stack 160 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x18)) (0x1115ab + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 160#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,160,8⟩)).writes s (((movM64R64Effect 0x1115ab 9 (.base 7 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115af_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,160,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115ab_111e7a_1116de : Checked Allowed p1115ab_111e7a_1116de := by
  apply Checked.row row1115ab
  ·
    apply OperandAt.region .stack 160 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x18)) (0x1115ab + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 160#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,160,8⟩)).writes s (((movM64R64Effect 0x1115ab 9 (.base 7 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115af_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,160,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115af_111d1c_1115e6 : Checked Allowed p1115af_111d1c_1115e6 := by
  apply Checked.row row1115af
  ·
    apply OperandAt.region .stack 264 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x20)) (0x1115af + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 264#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,264,8⟩)).writes s (((movM64R64Effect 0x1115af 10 (.base 7 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115b3_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,264,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115af_111d69_1115e6 : Checked Allowed p1115af_111d69_1115e6 := by
  apply Checked.row row1115af
  ·
    apply OperandAt.region .stack 264 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x20)) (0x1115af + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 264#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,264,8⟩)).writes s (((movM64R64Effect 0x1115af 10 (.base 7 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115b3_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,264,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115af_111e2e_1116de : Checked Allowed p1115af_111e2e_1116de := by
  apply Checked.row row1115af
  ·
    apply OperandAt.region .stack 168 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x20)) (0x1115af + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 168#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,168,8⟩)).writes s (((movM64R64Effect 0x1115af 10 (.base 7 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115b3_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,168,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115af_111e7a_1116de : Checked Allowed p1115af_111e7a_1116de := by
  apply Checked.row row1115af
  ·
    apply OperandAt.region .stack 168 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x20)) (0x1115af + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 168#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 32#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,168,8⟩)).writes s (((movM64R64Effect 0x1115af 10 (.base 7 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1115b3_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,168,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b3_111d1c_1115e6 : Checked Allowed p1115b3_111d1c_1115e6 := by
  apply Checked.row row1115b3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1115b3 0 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b6_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b3_111d69_1115e6 : Checked Allowed p1115b3_111d69_1115e6 := by
  apply Checked.row row1115b3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1115b3 0 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b6_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b3_111e2e_1116de : Checked Allowed p1115b3_111e2e_1116de := by
  apply Checked.row row1115b3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1115b3 0 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b6_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b3_111e7a_1116de : Checked Allowed p1115b3_111e7a_1116de := by
  apply Checked.row row1115b3
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((movR64R64Effect 0x1115b3 0 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b6_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b6_111d1c_1115e6 : Checked Allowed p1115b6_111d1c_1115e6 := by
  apply Checked.row row1115b6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((orR8R8Effect 0x1115b6 2 0 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b8_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b6_111d69_1115e6 : Checked Allowed p1115b6_111d69_1115e6 := by
  apply Checked.row row1115b6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((orR8R8Effect 0x1115b6 2 0 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b8_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b6_111e2e_1116de : Checked Allowed p1115b6_111e2e_1116de := by
  apply Checked.row row1115b6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((orR8R8Effect 0x1115b6 2 0 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b8_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b6_111e7a_1116de : Checked Allowed p1115b6_111e7a_1116de := by
  apply Checked.row row1115b6
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((orR8R8Effect 0x1115b6 2 0 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p1115b8_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b8_111d1c_1115e6 : Checked Allowed p1115b8_111d1c_1115e6 := by
  apply Checked.row row1115b8
  ·
    apply OperandAt.region .stack 272 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x28)) (0x1115b8 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 272#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,272,1⟩)).writes s (((movM8R8Effect 0x1115b8 3 0 (.base 7 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1115bb_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,272,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b8_111d69_1115e6 : Checked Allowed p1115b8_111d69_1115e6 := by
  apply Checked.row row1115b8
  ·
    apply OperandAt.region .stack 272 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x28)) (0x1115b8 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 272#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 7),(.relative .stack 232)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,272,1⟩)).writes s (((movM8R8Effect 0x1115b8 3 0 (.base 7 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1115bb_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,272,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b8_111e2e_1116de : Checked Allowed p1115b8_111e2e_1116de := by
  apply Checked.row row1115b8
  ·
    apply OperandAt.region .stack 176 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x28)) (0x1115b8 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 176#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,176,1⟩)).writes s (((movM8R8Effect 0x1115b8 3 0 (.base 7 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1115bb_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,176,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115b8_111e7a_1116de : Checked Allowed p1115b8_111e7a_1116de := by
  apply Checked.row row1115b8
  ·
    apply OperandAt.region .stack 176 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x28)) (0x1115b8 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 176#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 136#64 := old ((.reg 7),(.relative .stack 136)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 40#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,176,1⟩)).writes s (((movM8R8Effect 0x1115b8 3 0 (.base 7 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p1115bb_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,176,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bb_111d1c_1115e6 : Checked Allowed p1115bb_111d1c_1115e6 := by
  apply Checked.row row1115bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x1115bb 4 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p1115bf_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 176))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 64#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bb_111d69_1115e6 : Checked Allowed p1115bb_111d69_1115e6 := by
  apply Checked.row row1115bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x1115bb 4 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p1115bf_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 176))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 64#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 112#64 := old ((.reg 4),(.relative .stack 112)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bb_111e2e_1116de : Checked Allowed p1115bb_111e2e_1116de := by
  apply Checked.row row1115bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x1115bb 4 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p1115bf_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 64))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 64#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bb_111e7a_1116de : Checked Allowed p1115bb_111e7a_1116de := by
  apply Checked.row row1115bb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x1115bb 4 0x40) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p1115bf_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 64))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 64#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 0#64 := old ((.reg 4),(.relative .stack 0)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bf_111d1c_1115e6 : Checked Allowed p1115bf_111d1c_1115e6 := by
  apply Checked.row row1115bf
  ·
    apply OperandAt.region .stack 176 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64 := old ((.reg 4),(.relative .stack 176)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 176#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64 := old ((.reg 4),(.relative .stack 176)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x1115bf 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p1115c0_111d1c_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 3),(.relative .stack 320)),((.reg 4),(.relative .stack 184))]) (c := (Changes.mk [4,3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change (t.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64
          have upd : (t.GPR[gprIndex 3] : BitVec 64) = memLoad r.external ((.stack : Address).eval r) 64 := held.writes.1
          rw [loc] at upd
          have w176 : memLoad r.external (Area.stack.base s + 176#64) 64 = Area.stack.base s + 320#64 := old ((.slot 176),(.relative .stack 320)) (by decide)
          exact upd.trans w176
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64 := old ((.reg 4),(.relative .stack 176)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bf_111d69_1115e6 : Checked Allowed p1115bf_111d69_1115e6 := by
  apply Checked.row row1115bf
  ·
    apply OperandAt.region .stack 176 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64 := old ((.reg 4),(.relative .stack 176)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 176#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64 := old ((.reg 4),(.relative .stack 176)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x1115bf 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p1115c0_111d69_1115e6, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 3),(.relative .stack 360)),((.reg 4),(.relative .stack 184))]) (c := (Changes.mk [4,3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change (t.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64
          have upd : (t.GPR[gprIndex 3] : BitVec 64) = memLoad r.external ((.stack : Address).eval r) 64 := held.writes.1
          rw [loc] at upd
          have w176 : memLoad r.external (Area.stack.base s + 176#64) 64 = Area.stack.base s + 360#64 := old ((.slot 176),(.relative .stack 360)) (by decide)
          exact upd.trans w176
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 176#64 := old ((.reg 4),(.relative .stack 176)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bf_111e2e_1116de : Checked Allowed p1115bf_111e2e_1116de := by
  apply Checked.row row1115bf
  ·
    apply OperandAt.region .stack 64 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64 := old ((.reg 4),(.relative .stack 64)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 64#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64 := old ((.reg 4),(.relative .stack 64)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x1115bf 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p1115c0_111e2e_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 3),(.relative .stack 320)),((.reg 4),(.relative .stack 72))]) (c := (Changes.mk [4,3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change (t.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64
          have upd : (t.GPR[gprIndex 3] : BitVec 64) = memLoad r.external ((.stack : Address).eval r) 64 := held.writes.1
          rw [loc] at upd
          have w64 : memLoad r.external (Area.stack.base s + 64#64) 64 = Area.stack.base s + 320#64 := old ((.slot 64),(.relative .stack 320)) (by decide)
          exact upd.trans w64
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64 := old ((.reg 4),(.relative .stack 64)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115bf_111e7a_1116de : Checked Allowed p1115bf_111e7a_1116de := by
  apply Checked.row row1115bf
  ·
    apply OperandAt.region .stack 64 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64 := old ((.reg 4),(.relative .stack 64)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 64#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64 := old ((.reg 4),(.relative .stack 64)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x1115bf 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p1115c0_111e7a_1116de, ⟨points033,List.mem_of_getElem? (i := 33) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 3),(.relative .stack 360)),((.reg 4),(.relative .stack 72))]) (c := (Changes.mk [4,3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change (t.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64
          have upd : (t.GPR[gprIndex 3] : BitVec 64) = memLoad r.external ((.stack : Address).eval r) 64 := held.writes.1
          rw [loc] at upd
          have w64 : memLoad r.external (Area.stack.base s + 64#64) 64 = Area.stack.base s + 360#64 := old ((.slot 64),(.relative .stack 360)) (by decide)
          exact upd.trans w64
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 64#64 := old ((.reg 4),(.relative .stack 64)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115c0_111d1c_1115e6 : Checked Allowed p1115c0_111d1c_1115e6 := by
  apply Checked.row row1115c0
  ·
    apply OperandAt.region .stack 184 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64 := old ((.reg 4),(.relative .stack 184)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 184#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64 := old ((.reg 4),(.relative .stack 184)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x1115c0 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,12]; decide)
    refine ⟨p1115c2_111d1c_1115e6, ⟨points034,List.mem_of_getElem? (i := 34) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 192))]) (c := (Changes.mk [4,12] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 192#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64 := old ((.reg 4),(.relative .stack 184)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115c0_111d69_1115e6 : Checked Allowed p1115c0_111d69_1115e6 := by
  apply Checked.row row1115c0
  ·
    apply OperandAt.region .stack 184 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64 := old ((.reg 4),(.relative .stack 184)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 184#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64 := old ((.reg 4),(.relative .stack 184)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x1115c0 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,12]; decide)
    refine ⟨p1115c2_111d69_1115e6, ⟨points034,List.mem_of_getElem? (i := 34) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 192))]) (c := (Changes.mk [4,12] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 192#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 184#64 := old ((.reg 4),(.relative .stack 184)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115c0_111e2e_1116de : Checked Allowed p1115c0_111e2e_1116de := by
  apply Checked.row row1115c0
  ·
    apply OperandAt.region .stack 72 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64 := old ((.reg 4),(.relative .stack 72)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 72#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64 := old ((.reg 4),(.relative .stack 72)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x1115c0 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,12]; decide)
    refine ⟨p1115c2_111e2e_1116de, ⟨points034,List.mem_of_getElem? (i := 34) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 80))]) (c := (Changes.mk [4,12] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 80#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64 := old ((.reg 4),(.relative .stack 72)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p1115c0_111e7a_1116de : Checked Allowed p1115c0_111e7a_1116de := by
  apply Checked.row row1115c0
  ·
    apply OperandAt.region .stack 72 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64 := old ((.reg 4),(.relative .stack 72)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 72#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64 := old ((.reg 4),(.relative .stack 72)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x1115c0 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,12]; decide)
    refine ⟨p1115c2_111e7a_1116de, ⟨points034,List.mem_of_getElem? (i := 34) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 80))]) (c := (Changes.mk [4,12] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 80#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 72#64 := old ((.reg 4),(.relative .stack 72)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage033 : ∀ pt ∈ points033, Checked Allowed pt := by
  simp only [points033, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1115ab_111d1c_1115e6, checked_p1115ab_111d69_1115e6, checked_p1115ab_111e2e_1116de, checked_p1115ab_111e7a_1116de, checked_p1115af_111d1c_1115e6, checked_p1115af_111d69_1115e6, checked_p1115af_111e2e_1116de, checked_p1115af_111e7a_1116de, checked_p1115b3_111d1c_1115e6, checked_p1115b3_111d69_1115e6, checked_p1115b3_111e2e_1116de, checked_p1115b3_111e7a_1116de, checked_p1115b6_111d1c_1115e6, checked_p1115b6_111d69_1115e6, checked_p1115b6_111e2e_1116de, checked_p1115b6_111e7a_1116de, checked_p1115b8_111d1c_1115e6, checked_p1115b8_111d69_1115e6, checked_p1115b8_111e2e_1116de, checked_p1115b8_111e7a_1116de, checked_p1115bb_111d1c_1115e6, checked_p1115bb_111d69_1115e6, checked_p1115bb_111e2e_1116de, checked_p1115bb_111e7a_1116de, checked_p1115bf_111d1c_1115e6, checked_p1115bf_111d69_1115e6, checked_p1115bf_111e2e_1116de, checked_p1115bf_111e7a_1116de, checked_p1115c0_111d1c_1115e6, checked_p1115c0_111d69_1115e6, checked_p1115c0_111e2e_1116de, checked_p1115c0_111e7a_1116de⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
