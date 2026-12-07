-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page045

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p1127fd_11214f : Checked Allowed p1127fd_11214f := by
  apply Checked.row row1127fd
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((andR64R64Effect 0x1127fd 6 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p112800_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112800_11214f : Checked Allowed p112800_11214f := by
  apply Checked.row row112800
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((xorR64R64Effect 0x112800 6 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p112803_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112803_11214f : Checked Allowed p112803_11214f := by
  apply Checked.row row112803
  ·
    apply OperandAt.region .stack 255 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 7#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x7)) (0x112803 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 255#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 7#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,255,1⟩)).writes s (((movM8R8Effect 0x112803 4 2 (.sib 4 none 0 (.d8 0x7))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p112807_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,255,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112807_11214f : Checked Allowed p112807_11214f := by
  apply Checked.row row112807
  ·
    apply OperandAt.region .stack 255 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 7#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x7)) (0x112807 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 255#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 7#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [2] none).writes s (((movzxR32M8Effect 0x112807 5 2 (.sib 4 none 0 (.d8 0x7))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11280c_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11280c_11214f : Checked Allowed p11280c_11214f := by
  apply Checked.row row11280c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((xorR64R64Effect 0x11280c 15 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p11280f_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11280f_11214f : Checked Allowed p11280f_11214f := by
  apply Checked.row row11280f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((negR64Effect 0x11280f 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p112812_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112812_11214f : Checked Allowed p112812_11214f := by
  apply Checked.row row112812
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((andR64R64Effect 0x112812 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p112815_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112815_11214f : Checked Allowed p112815_11214f := by
  apply Checked.row row112815
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((xorR64R64Effect 0x112815 2 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p112818_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112818_11214f : Checked Allowed p112818_11214f := by
  apply Checked.row row112818
  ·
    apply OperandAt.region .output 0 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 .none) (0x112818 + BitVec.ofNat 64 3)) : Address).eval r = Area.output.base s + 0#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 0#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,0,8⟩)).writes s (((movM64R64Effect 0x112818 1 (.base 7 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p11281b_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.output,0,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11281b_11214f : Checked Allowed p11281b_11214f := by
  apply Checked.row row11281b
  ·
    apply OperandAt.region .output 8 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x8)) (0x11281b + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 8#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 8#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,8,8⟩)).writes s (((movM64R64Effect 0x11281b 10 (.base 7 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p11281f_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.output,8,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11281f_11214f : Checked Allowed p11281f_11214f := by
  apply Checked.row row11281f
  ·
    apply OperandAt.region .output 16 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x10)) (0x11281f + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 16#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 16#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,16,8⟩)).writes s (((movM64R64Effect 0x11281f 6 (.base 7 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p112823_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.output,16,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112823_11214f : Checked Allowed p112823_11214f := by
  apply Checked.row row112823
  ·
    apply OperandAt.region .output 24 (by decide) (by decide)
    · intro s r old
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 7 (.d8 0x18)) (0x112823 + BitVec.ofNat 64 4)) : Address).eval r = Area.output.base s + 24#64 := by
      have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 7]) 24#64 = _
      rw [vrdi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.output,24,8⟩)).writes s (((movM64R64Effect 0x112823 2 (.base 7 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p112827_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.output,24,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112827_11214f : Checked Allowed p112827_11214f := by
  apply Checked.row row112827
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x112827 4 0x10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p11282b_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 264))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 16#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11282b_11214f : Checked Allowed p11282b_11214f := by
  apply Checked.row row11282b
  ·
    apply OperandAt.region .stack 264 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 264#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x11282b 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p11282c_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 272))]) (c := (Changes.mk [4,3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 264#64 := old ((.reg 4),(.relative .stack 264)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11282c_11214f : Checked Allowed p11282c_11214f := by
  apply Checked.row row11282c
  ·
    apply OperandAt.region .stack 272 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64 := old ((.reg 4),(.relative .stack 272)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 272#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64 := old ((.reg 4),(.relative .stack 272)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,12] none).writes s (((popR64Effect 0x11282c 2 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,12]; decide)
    refine ⟨p11282e_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 280))]) (c := (Changes.mk [4,12] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 272#64 := old ((.reg 4),(.relative .stack 272)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11282e_11214f : Checked Allowed p11282e_11214f := by
  apply Checked.row row11282e
  ·
    apply OperandAt.region .stack 280 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64 := old ((.reg 4),(.relative .stack 280)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 280#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64 := old ((.reg 4),(.relative .stack 280)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,13] none).writes s (((popR64Effect 0x11282e 2 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,13]; decide)
    refine ⟨p112830_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 288))]) (c := (Changes.mk [4,13] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64 := old ((.reg 4),(.relative .stack 280)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112830_11214f : Checked Allowed p112830_11214f := by
  apply Checked.row row112830
  ·
    apply OperandAt.region .stack 288 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 288#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,14] none).writes s (((popR64Effect 0x112830 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,14]; decide)
    refine ⟨p112832_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 14),(.relative .output 0)),((.reg 4),(.relative .stack 296))]) (c := (Changes.mk [4,14] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change (t.GPR[gprIndex 14] : BitVec 64) = Area.output.base s + 0#64
          have upd : (t.GPR[gprIndex 14] : BitVec 64) = memLoad r.external ((.stack : Address).eval r) 64 := held.writes.1
          rw [loc] at upd
          have w288 : memLoad r.external (Area.stack.base s + 288#64) 64 = Area.output.base s + 0#64 := old ((.slot 288),(.relative .output 0)) (by decide)
          exact upd.trans w288
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112832_11214f : Checked Allowed p112832_11214f := by
  apply Checked.row row112832
  ·
    apply OperandAt.region .stack 296 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.stack : Address).eval r = Area.stack.base s + 296#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4,15] none).writes s (((popR64Effect 0x112832 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,15]; decide)
    refine ⟨p112834_11214f, ⟨points072,List.mem_of_getElem? (i := 72) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 304))]) (c := (Changes.mk [4,15] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112834_11214f : Checked Allowed p112834_11214f := by
  apply Checked.row row112834
  ·
    apply OperandAt.region .stack 304 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro _ s r old
      have target : memLoad r.external (stackPtr r) 64 = (0x11214f : BitVec 64) := by
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
        have w304 : memLoad r.external (Area.stack.base s + 304#64) 64 = 0x11214f := old ((.slot 304),(.literal 0x11214f)) (by decide)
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
    refine ⟨p11214f, ⟨points068,List.mem_of_getElem? (i := 68) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      apply held.rip.trans
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      have w304 : memLoad r.external (Area.stack.base s + 304#64) 64 = 0x11214f := old ((.slot 304),(.literal 0x11214f)) (by decide)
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

theorem checked_p11411e : Checked Allowed p11411e := by
  apply Checked.returned rfl
  intro s r old
  have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 712#64 := old ((.reg 4),(.relative .stack 712)) (by decide)
  rw [show stackPtr r = _ from vrsp]
  simp only [Area.base,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem checkedPage072 : ∀ pt ∈ points072, Checked Allowed pt := by
  simp only [points072, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p1127fd_11214f, checked_p112800_11214f, checked_p112803_11214f, checked_p112807_11214f, checked_p11280c_11214f, checked_p11280f_11214f, checked_p112812_11214f, checked_p112815_11214f, checked_p112818_11214f, checked_p11281b_11214f, checked_p11281f_11214f, checked_p112823_11214f, checked_p112827_11214f, checked_p11282b_11214f, checked_p11282c_11214f, checked_p11282e_11214f, checked_p112830_11214f, checked_p112832_11214f, checked_p112834_11214f, checked_p11411e⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
