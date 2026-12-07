-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page042
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page043

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p112720_11214f : Checked Allowed p112720_11214f := by
  apply Checked.row row112720
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((addR64R64Effect 0x112720 6 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p112723_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112723_11214f : Checked Allowed p112723_11214f := by
  apply Checked.row row112723
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((notR64Effect 0x112723 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112726_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112726_11214f : Checked Allowed p112726_11214f := by
  apply Checked.row row112726
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((movR64R64Effect 0x112726 15 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112729_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112729_11214f : Checked Allowed p112729_11214f := by
  apply Checked.row row112729
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x112729 15 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p11272c_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11272c_11214f : Checked Allowed p11272c_11214f := by
  apply Checked.row row11272c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((orR64R64Effect 0x11272c 3 9) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p11272f_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11272f_11214f : Checked Allowed p11272f_11214f := by
  apply Checked.row row11272f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((andR64R64Effect 0x11272f 3 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112732_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112732_11214f : Checked Allowed p112732_11214f := by
  apply Checked.row row112732
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((orR64R64Effect 0x112732 3 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112735_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112735_11214f : Checked Allowed p112735_11214f := by
  apply Checked.row row112735
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((shrR64Effect 0x112735 4 3 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112739_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112739_11214f : Checked Allowed p112739_11214f := by
  apply Checked.row row112739
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x112739 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,256,8⟩)).writes s (((movM64R64Effect 0x112739 3 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p11273e_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,256,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11273e_11214f : Checked Allowed p11273e_11214f := by
  apply Checked.row row11273e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((xorR32R32Effect 0x11273e 2 3 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112740_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112740_11214f : Checked Allowed p112740_11214f := by
  apply Checked.row row112740
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x112740 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [3] none).writes s (((subR64M64Effect 0x112740 3 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112745_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112745_11214f : Checked Allowed p112745_11214f := by
  apply Checked.row row112745
  ·
    apply OperandAt.region .modulus 16 (by decide) (by decide)
    · intro s r old
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 16#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 1 (.d8 0x10)) (0x112745 + BitVec.ofNat 64 4)) : Address).eval r = Area.modulus.base s + 16#64 := by
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 16#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movR64M64Effect 0x112745 15 (.base 1 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112749_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112749_11214f : Checked Allowed p112749_11214f := by
  apply Checked.row row112749
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x112749 13 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p11274c_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11274c_11214f : Checked Allowed p11274c_11214f := by
  apply Checked.row row11274c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((subR64R64Effect 0x11274c 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p11274f_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11274f_11214f : Checked Allowed p11274f_11214f := by
  apply Checked.row row11274f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((sarR64Effect 0x11274f 4 3 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112753_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112753_11214f : Checked Allowed p112753_11214f := by
  apply Checked.row row112753
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [3] none).writes s (((addR64R64Effect 0x112753 3 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p112756_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [3] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112756_11214f : Checked Allowed p112756_11214f := by
  apply Checked.row row112756
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((notR64Effect 0x112756 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112759_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112759_11214f : Checked Allowed p112759_11214f := by
  apply Checked.row row112759
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x112759 13 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p11275c_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11275c_11214f : Checked Allowed p11275c_11214f := by
  apply Checked.row row11275c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((andR64R64Effect 0x11275c 13 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p11275f_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11275f_11214f : Checked Allowed p11275f_11214f := by
  apply Checked.row row11275f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((orR64R64Effect 0x11275f 15 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112762_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112762_11214f : Checked Allowed p112762_11214f := by
  apply Checked.row row112762
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((andR64R64Effect 0x112762 15 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112765_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112765_11214f : Checked Allowed p112765_11214f := by
  apply Checked.row row112765
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((orR64R64Effect 0x112765 15 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112768_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112768_11214f : Checked Allowed p112768_11214f := by
  apply Checked.row row112768
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((shrR64Effect 0x112768 4 15 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p11276c_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11276c_11214f : Checked Allowed p11276c_11214f := by
  apply Checked.row row11276c
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x11276c + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,256,8⟩)).writes s (((movM64R64Effect 0x11276c 15 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p112771_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,256,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112771_11214f : Checked Allowed p112771_11214f := by
  apply Checked.row row112771
  ·
    apply OperandAt.region .stack 256 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x112771 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 256#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 248#64 := old ((.reg 4),(.relative .stack 248)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [13] none).writes s (((movR64M64Effect 0x112771 13 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p112776_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112776_11214f : Checked Allowed p112776_11214f := by
  apply Checked.row row112776
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((xorR32R32Effect 0x112776 3 15 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p112779_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112779_11214f : Checked Allowed p112779_11214f := by
  apply Checked.row row112779
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((subR64R64Effect 0x112779 15 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p11277c_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11277c_11214f : Checked Allowed p11277c_11214f := by
  apply Checked.row row11277c
  ·
    apply OperandAt.region .modulus 24 (by decide) (by decide)
    · intro s r old
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 24#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 1 (.d8 0x18)) (0x11277c + BitVec.ofNat 64 4)) : Address).eval r = Area.modulus.base s + 24#64 := by
      have vrcx : (r.GPR[gprIndex 1] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 1),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 1]) 24#64 = _
      rw [vrcx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x11277c 1 (.base 1 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p112780_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112780_11214f : Checked Allowed p112780_11214f := by
  apply Checked.row row112780
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((movR64R64Effect 0x112780 13 1) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p112783_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112783_11214f : Checked Allowed p112783_11214f := by
  apply Checked.row row112783
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [13] none).writes s (((subR64R64Effect 0x112783 13 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [13]; decide)
    refine ⟨p112786_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [13] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p112786_11214f : Checked Allowed p112786_11214f := by
  apply Checked.row row112786
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((sarR64Effect 0x112786 4 15 63) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p11278a_11214f, ⟨points070,List.mem_of_getElem? (i := 70) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11278a_11214f : Checked Allowed p11278a_11214f := by
  apply Checked.row row11278a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [15] none).writes s (((addR64R64Effect 0x11278a 15 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p11278d_11214f, ⟨points071,List.mem_of_getElem? (i := 71) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage070 : ∀ pt ∈ points070, Checked Allowed pt := by
  simp only [points070, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p112720_11214f, checked_p112723_11214f, checked_p112726_11214f, checked_p112729_11214f, checked_p11272c_11214f, checked_p11272f_11214f, checked_p112732_11214f, checked_p112735_11214f, checked_p112739_11214f, checked_p11273e_11214f, checked_p112740_11214f, checked_p112745_11214f, checked_p112749_11214f, checked_p11274c_11214f, checked_p11274f_11214f, checked_p112753_11214f, checked_p112756_11214f, checked_p112759_11214f, checked_p11275c_11214f, checked_p11275f_11214f, checked_p112762_11214f, checked_p112765_11214f, checked_p112768_11214f, checked_p11276c_11214f, checked_p112771_11214f, checked_p112776_11214f, checked_p112779_11214f, checked_p11277c_11214f, checked_p112780_11214f, checked_p112783_11214f, checked_p112786_11214f, checked_p11278a_11214f⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
