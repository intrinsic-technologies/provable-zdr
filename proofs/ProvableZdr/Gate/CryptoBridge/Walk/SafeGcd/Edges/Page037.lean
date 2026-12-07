-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page013

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p11164b_111d1c : Checked Allowed p11164b_111d1c := by
  apply Checked.row row11164b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x11164b 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11164d_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11164b_111d69 : Checked Allowed p11164b_111d69 := by
  apply Checked.row row11164b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x11164b 2 1 0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p11164d_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11164d_111d1c : Checked Allowed p11164d_111d1c := by
  apply Checked.row row11164d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((shlR64ClEffect 0x11164d 3 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111650_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11164d_111d69 : Checked Allowed p11164d_111d69 := by
  apply Checked.row row11164d
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((shlR64ClEffect 0x11164d 3 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111650_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [6] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111650_111d1c : Checked Allowed p111650_111d1c := by
  apply Checked.row row111650
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x111650 2 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111652_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111650_111d69 : Checked Allowed p111650_111d69 := by
  apply Checked.row row111650
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR32R32Effect 0x111650 2 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111652_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111652_111d1c : Checked Allowed p111652_111d1c := by
  apply Checked.row row111652
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((shrR64ClEffect 0x111652 3 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111655_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111652_111d69 : Checked Allowed p111652_111d69 := by
  apply Checked.row row111652
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((shrR64ClEffect 0x111652 3 2) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111655_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111655_111d1c : Checked Allowed p111655_111d1c := by
  apply Checked.row row111655
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((orR64R64Effect 0x111655 11 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111658_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111655_111d69 : Checked Allowed p111655_111d69 := by
  apply Checked.row row111655
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [11] none).writes s (((orR64R64Effect 0x111655 11 8) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [11]; decide)
    refine ⟨p111658_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [11] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111658_111d1c : Checked Allowed p111658_111d1c := by
  apply Checked.row row111658
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((orR64R64Effect 0x111658 14 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p11165b_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111658_111d69 : Checked Allowed p111658_111d69 := by
  apply Checked.row row111658
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [14] none).writes s (((orR64R64Effect 0x111658 14 7) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p11165b_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11165b_111d1c : Checked Allowed p11165b_111d1c := by
  apply Checked.row row11165b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((orR64R64Effect 0x11165b 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11165e_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11165b_111d69 : Checked Allowed p11165b_111d69 := by
  apply Checked.row row11165b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((orR64R64Effect 0x11165b 2 6) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p11165e_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [2] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11165e_111d1c : Checked Allowed p11165e_111d1c := by
  apply Checked.row row11165e
  ·
    apply OperandAt.region .stack 320 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 0#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 .none) (0x11165e + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 320#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 0#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,320,8⟩)).writes s (((movM64R64Effect 0x11165e 2 (.base 3 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111661_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,320,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11165e_111d69 : Checked Allowed p11165e_111d69 := by
  apply Checked.row row11165e
  ·
    apply OperandAt.region .stack 360 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 0#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 .none) (0x11165e + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 360#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 0#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,360,8⟩)).writes s (((movM64R64Effect 0x11165e 2 (.base 3 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111661_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,360,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111661_111d1c : Checked Allowed p111661_111d1c := by
  apply Checked.row row111661
  ·
    apply OperandAt.region .stack 328 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 8#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x8)) (0x111661 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 328#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 8#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,328,8⟩)).writes s (((movM64R64Effect 0x111661 14 (.base 3 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111665_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,328,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111661_111d69 : Checked Allowed p111661_111d69 := by
  apply Checked.row row111661
  ·
    apply OperandAt.region .stack 368 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 8#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x8)) (0x111661 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 368#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 8#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,368,8⟩)).writes s (((movM64R64Effect 0x111661 14 (.base 3 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111665_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,368,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111665_111d1c : Checked Allowed p111665_111d1c := by
  apply Checked.row row111665
  ·
    apply OperandAt.region .stack 336 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 16#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x10)) (0x111665 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 336#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 16#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,336,8⟩)).writes s (((movM64R64Effect 0x111665 11 (.base 3 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111669_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,336,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111665_111d69 : Checked Allowed p111665_111d69 := by
  apply Checked.row row111665
  ·
    apply OperandAt.region .stack 376 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 16#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x10)) (0x111665 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 376#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 16#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,376,8⟩)).writes s (((movM64R64Effect 0x111665 11 (.base 3 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111669_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,376,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111669_111d1c : Checked Allowed p111669_111d1c := by
  apply Checked.row row111669
  ·
    apply OperandAt.region .stack 344 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 24#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x18)) (0x111669 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 344#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 24#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,344,8⟩)).writes s (((movM64R64Effect 0x111669 9 (.base 3 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p11166d_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,344,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111669_111d69 : Checked Allowed p111669_111d69 := by
  apply Checked.row row111669
  ·
    apply OperandAt.region .stack 384 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 24#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x18)) (0x111669 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 384#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 24#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,384,8⟩)).writes s (((movM64R64Effect 0x111669 9 (.base 3 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p11166d_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,384,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11166d_111d1c : Checked Allowed p11166d_111d1c := by
  apply Checked.row row11166d
  ·
    apply OperandAt.region .stack 352 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 32#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x20)) (0x11166d + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 352#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 3),(.relative .stack 320)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 32#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,352,1⟩)).writes s (((movM8R8Effect 0x11166d 4 10 (.base 3 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111671_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,352,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p11166d_111d69 : Checked Allowed p11166d_111d69 := by
  apply Checked.row row11166d
  ·
    apply OperandAt.region .stack 392 (by decide) (by decide)
    · intro s r old
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 32#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 3 (.d8 0x20)) (0x11166d + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 392#64 := by
      have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 3),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 3]) 32#64 = _
      rw [vrbx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,392,1⟩)).writes s (((movM8R8Effect 0x11166d 4 10 (.base 3 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111671_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,392,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111671_111d1c : Checked Allowed p111671_111d1c := by
  apply Checked.row row111671
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x111671 4 0x30) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p111675_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 280))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 48#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111671_111d69 : Checked Allowed p111671_111d69 := by
  apply Checked.row row111671
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x111671 4 0x30) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p111675_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 280))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 280#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 48#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 232#64 := old ((.reg 4),(.relative .stack 232)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111675_111d1c : Checked Allowed p111675_111d1c := by
  apply Checked.row row111675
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
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x111675 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p111676_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 288))]) (c := (Changes.mk [4,3] none)) pre held writes old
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

theorem checked_p111675_111d69 : Checked Allowed p111675_111d69 := by
  apply Checked.row row111675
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
    have writes : (Changes.mk [4,3] none).writes s (((popR64Effect 0x111675 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,3]; decide)
    refine ⟨p111676_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 288))]) (c := (Changes.mk [4,3] none)) pre held writes old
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

theorem checked_p111676_111d1c : Checked Allowed p111676_111d1c := by
  apply Checked.row row111676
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
    have writes : (Changes.mk [4,14] none).writes s (((popR64Effect 0x111676 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,14]; decide)
    refine ⟨p111678_111d1c, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 296))]) (c := (Changes.mk [4,14] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111676_111d69 : Checked Allowed p111676_111d69 := by
  apply Checked.row row111676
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
    have writes : (Changes.mk [4,14] none).writes s (((popR64Effect 0x111676 2 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,14]; decide)
    refine ⟨p111678_111d69, ⟨points037,List.mem_of_getElem? (i := 37) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 296))]) (c := (Changes.mk [4,14] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.2
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64 := old ((.reg 4),(.relative .stack 288)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111678_111d1c : Checked Allowed p111678_111d1c := by
  apply Checked.row row111678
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
    have writes : (Changes.mk [4,5] none).writes s (((popR64Effect 0x111678 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,5]; decide)
    refine ⟨p111679_111d1c, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 304))]) (c := (Changes.mk [4,5] none)) pre held writes old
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

theorem checked_p111678_111d69 : Checked Allowed p111678_111d69 := by
  apply Checked.row row111678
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
    have writes : (Changes.mk [4,5] none).writes s (((popR64Effect 0x111678 1 5) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4,5]; decide)
    refine ⟨p111679_111d69, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 304))]) (c := (Changes.mk [4,5] none)) pre held writes old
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

theorem checkedPage037 : ∀ pt ∈ points037, Checked Allowed pt := by
  simp only [points037, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p11164b_111d1c, checked_p11164b_111d69, checked_p11164d_111d1c, checked_p11164d_111d69, checked_p111650_111d1c, checked_p111650_111d69, checked_p111652_111d1c, checked_p111652_111d69, checked_p111655_111d1c, checked_p111655_111d69, checked_p111658_111d1c, checked_p111658_111d69, checked_p11165b_111d1c, checked_p11165b_111d69, checked_p11165e_111d1c, checked_p11165e_111d69, checked_p111661_111d1c, checked_p111661_111d69, checked_p111665_111d1c, checked_p111665_111d69, checked_p111669_111d1c, checked_p111669_111d69, checked_p11166d_111d1c, checked_p11166d_111d69, checked_p111671_111d1c, checked_p111671_111d69, checked_p111675_111d1c, checked_p111675_111d69, checked_p111676_111d1c, checked_p111676_111d69, checked_p111678_111d1c, checked_p111678_111d69⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
