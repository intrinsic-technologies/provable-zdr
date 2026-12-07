-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page027
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page028
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page029

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111b7a : Checked Allowed p111b7a := by
  apply Checked.row row111b7a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((subR64Imm32Effect 0x111b7a 4 0x158) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p111b81, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 312))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 344#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 656#64 := old ((.reg 4),(.relative .stack 656)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b81 : Checked Allowed p111b81 := by
  apply Checked.row row111b81
  ·
    apply OperandAt.region .stack 608 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 296#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x128)) (0x111b81 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 608#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 296#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,608,8⟩)).writes s (((movM64R64Effect 0x111b81 1 (.sib 4 none 0 (.d32 0x128))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b89, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,608,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b89 : Checked Allowed p111b89 := by
  apply Checked.row row111b89
  ·
    apply OperandAt.region .stack 600 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 288#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x120)) (0x111b89 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 600#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 288#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,600,8⟩)).writes s (((movM64R64Effect 0x111b89 7 (.sib 4 none 0 (.d32 0x120))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111b91, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 600),(.relative .output 0))]) (c := (Changes.mk [] (some ⟨.stack,600,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change memLoad t.external (Area.stack.base s + 600#64) 64 = Area.output.base s + 0#64
        have upd : memLoad t.external (((.operand (.sib 4 none 0 (.d32 0x120)) (0x111b89 + BitVec.ofNat 64 8)) : Address).eval r) 64 = (r.GPR[gprIndex 7] : BitVec 64) := held.writes
        rw [loc] at upd
        have vrdi : (r.GPR[gprIndex 7] : BitVec 64) = Area.output.base s + 0#64 := old ((.reg 7),(.relative .output 0)) (by decide)
        exact upd.trans vrdi
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b91 : Checked Allowed p111b91 := by
  apply Checked.row row111b91
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((movR64Imm64Effect 0x111b91 9 0x7fffffffffffffff) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111b9b, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b9b : Checked Allowed p111b9b := by
  apply Checked.row row111b9b
  ·
    apply OperandAt.region .input 0 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x111b9b + BitVec.ofNat 64 3)) : Address).eval r = Area.input.base s + 0#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111b9b 0 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111b9e, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111b9e : Checked Allowed p111b9e := by
  apply Checked.row row111b9e
  ·
    apply OperandAt.region .stack 576 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 264#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x108)) (0x111b9e + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 576#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 264#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,576,8⟩)).writes s (((movM64R64Effect 0x111b9e 0 (.sib 4 none 0 (.d32 0x108))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111ba6, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,576,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ba6 : Checked Allowed p111ba6 := by
  apply Checked.row row111ba6
  ·
    apply OperandAt.region .input 8 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x8)) (0x111ba6 + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 8#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111ba6 0 (.base 6 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111baa, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111baa : Checked Allowed p111baa := by
  apply Checked.row row111baa
  ·
    apply OperandAt.region .stack 592 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 280#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x118)) (0x111baa + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 592#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 280#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,592,8⟩)).writes s (((movM64R64Effect 0x111baa 0 (.sib 4 none 0 (.d32 0x118))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111bb2, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,592,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bb2 : Checked Allowed p111bb2 := by
  apply Checked.row row111bb2
  ·
    apply OperandAt.region .input 16 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x10)) (0x111bb2 + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 16#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111bb2 0 (.base 6 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111bb6, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bb6 : Checked Allowed p111bb6 := by
  apply Checked.row row111bb6
  ·
    apply OperandAt.region .stack 568 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 256#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x100)) (0x111bb6 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 568#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 256#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,568,8⟩)).writes s (((movM64R64Effect 0x111bb6 0 (.sib 4 none 0 (.d32 0x100))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111bbe, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,568,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bbe : Checked Allowed p111bbe := by
  apply Checked.row row111bbe
  ·
    apply OperandAt.region .input 24 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x111bbe + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 24#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111bbe 0 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111bc2, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bc2 : Checked Allowed p111bc2 := by
  apply Checked.row row111bc2
  ·
    apply OperandAt.region .stack 584 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 272#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x110)) (0x111bc2 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 584#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 272#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,584,8⟩)).writes s (((movM64R64Effect 0x111bc2 0 (.sib 4 none 0 (.d32 0x110))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111bca, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,584,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bca : Checked Allowed p111bca := by
  apply Checked.row row111bca
  ·
    apply OperandAt.region .modulus 24 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x18)) (0x111bca + BitVec.ofNat 64 4)) : Address).eval r = Area.modulus.base s + 24#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111bca 0 (.base 2 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111bce, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bce : Checked Allowed p111bce := by
  apply Checked.row row111bce
  ·
    apply OperandAt.region .stack 424 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x70)) (0x111bce + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 424#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 112#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,424,8⟩)).writes s (((movM64R64Effect 0x111bce 0 (.sib 4 none 0 (.d8 0x70))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111bd3, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,424,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bd3 : Checked Allowed p111bd3 := by
  apply Checked.row row111bd3
  ·
    apply OperandAt.region .modulus 16 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x10)) (0x111bd3 + BitVec.ofNat 64 4)) : Address).eval r = Area.modulus.base s + 16#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111bd3 0 (.base 2 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111bd7, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bd7 : Checked Allowed p111bd7 := by
  apply Checked.row row111bd7
  ·
    apply OperandAt.region .stack 416 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 104#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x68)) (0x111bd7 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 416#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 104#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,416,8⟩)).writes s (((movM64R64Effect 0x111bd7 0 (.sib 4 none 0 (.d8 0x68))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111bdc, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,416,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bdc : Checked Allowed p111bdc := by
  apply Checked.row row111bdc
  ·
    apply OperandAt.region .modulus 0 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 .none) (0x111bdc + BitVec.ofNat 64 3)) : Address).eval r = Area.modulus.base s + 0#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111bdc 0 (.base 2 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111bdf, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bdf : Checked Allowed p111bdf := by
  apply Checked.row row111bdf
  ·
    apply OperandAt.region .stack 440 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 128#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x80)) (0x111bdf + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 440#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 128#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,440,8⟩)).writes s (((movM64R64Effect 0x111bdf 2 (.sib 4 none 0 (.d32 0x80))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111be7, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 440),(.relative .modulus 0))]) (c := (Changes.mk [] (some ⟨.stack,440,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change memLoad t.external (Area.stack.base s + 440#64) 64 = Area.modulus.base s + 0#64
        have upd : memLoad t.external (((.operand (.sib 4 none 0 (.d32 0x80)) (0x111bdf + BitVec.ofNat 64 8)) : Address).eval r) 64 = (r.GPR[gprIndex 2] : BitVec 64) := held.writes
        rw [loc] at upd
        have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
        exact upd.trans vrdx
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111be7 : Checked Allowed p111be7 := by
  apply Checked.row row111be7
  ·
    apply OperandAt.region .modulus 8 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x8)) (0x111be7 + BitVec.ofNat 64 4)) : Address).eval r = Area.modulus.base s + 8#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 2),(.relative .modulus 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x111be7 1 (.base 2 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111beb, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111beb : Checked Allowed p111beb := by
  apply Checked.row row111beb
  ·
    apply OperandAt.region .stack 408 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 96#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x60)) (0x111beb + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 408#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 96#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,408,8⟩)).writes s (((movM64R64Effect 0x111beb 1 (.sib 4 none 0 (.d8 0x60))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111bf0, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,408,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bf0 : Checked Allowed p111bf0 := by
  apply Checked.row row111bf0
  ·
    apply OperandAt.region .stack 400 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 88#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x58)) (0x111bf0 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 400#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 88#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,400,8⟩)).writes s (((movM64R64Effect 0x111bf0 0 (.sib 4 none 0 (.d8 0x58))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111bf5, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,400,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bf5 : Checked Allowed p111bf5 := by
  apply Checked.row row111bf5
  ·
    apply OperandAt.region .stack 432 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 120#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x78)) (0x111bf5 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 432#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 120#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,432,1⟩)).writes s (((movM8Imm8Effect 0x111bf5 (.sib 4 none 0 (.d8 0x78)) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111bfa, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,432,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bfa : Checked Allowed p111bfa := by
  apply Checked.row row111bfa
  ·
    apply OperandAt.region .input 24 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x18)) (0x111bfa + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 24#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 24#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111bfa 0 (.base 6 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111bfe, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111bfe : Checked Allowed p111bfe := by
  apply Checked.row row111bfe
  ·
    apply OperandAt.region .stack 472 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 160#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xa0)) (0x111bfe + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 472#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 160#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,472,8⟩)).writes s (((movM64R64Effect 0x111bfe 0 (.sib 4 none 0 (.d32 0xa0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111c06, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,472,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c06 : Checked Allowed p111c06 := by
  apply Checked.row row111c06
  ·
    apply OperandAt.region .input 16 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x10)) (0x111c06 + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 16#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 16#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111c06 0 (.base 6 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111c0a, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c0a : Checked Allowed p111c0a := by
  apply Checked.row row111c0a
  ·
    apply OperandAt.region .stack 464 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 152#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x98)) (0x111c0a + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 464#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 152#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,464,8⟩)).writes s (((movM64R64Effect 0x111c0a 0 (.sib 4 none 0 (.d32 0x98))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111c12, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,464,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c12 : Checked Allowed p111c12 := by
  apply Checked.row row111c12
  ·
    apply OperandAt.region .input 0 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 .none) (0x111c12 + BitVec.ofNat 64 3)) : Address).eval r = Area.input.base s + 0#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 0#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111c12 0 (.base 6 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111c15, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c15 : Checked Allowed p111c15 := by
  apply Checked.row row111c15
  ·
    apply OperandAt.region .input 8 (by decide) (by decide)
    · intro s r old
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 6 (.d8 0x8)) (0x111c15 + BitVec.ofNat 64 4)) : Address).eval r = Area.input.base s + 8#64 := by
      have vrsi : (r.GPR[gprIndex 6] : BitVec 64) = Area.input.base s + 0#64 := old ((.reg 6),(.relative .input 0)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 6]) 8#64 = _
      rw [vrsi]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x111c15 1 (.base 6 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111c19, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c19 : Checked Allowed p111c19 := by
  apply Checked.row row111c19
  ·
    apply OperandAt.region .stack 456 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 144#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x90)) (0x111c19 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 456#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 144#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,456,8⟩)).writes s (((movM64R64Effect 0x111c19 1 (.sib 4 none 0 (.d32 0x90))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111c21, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,456,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c21 : Checked Allowed p111c21 := by
  apply Checked.row row111c21
  ·
    apply OperandAt.region .stack 448 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 136#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x88)) (0x111c21 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 448#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 136#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,448,8⟩)).writes s (((movM64R64Effect 0x111c21 0 (.sib 4 none 0 (.d32 0x88))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111c29, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,448,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c29 : Checked Allowed p111c29 := by
  apply Checked.row row111c29
  ·
    apply OperandAt.region .stack 480 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 168#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xa8)) (0x111c29 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 480#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 168#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,480,1⟩)).writes s (((movM8Imm8Effect 0x111c29 (.sib 4 none 0 (.d32 0xa8)) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111c31, ⟨points059,List.mem_of_getElem? (i := 59) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,480,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111c31 : Checked Allowed p111c31 := by
  apply Checked.row row111c31
  ·
    apply OperandAt.region .stack 520 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 208#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xd0)) (0x111c31 + BitVec.ofNat 64 12)) : Address).eval r = Area.stack.base s + 520#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 208#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,520,8⟩)).writes s (((movM64Imm32Effect 0x111c31 (.sib 4 none 0 (.d32 0xd0)) 0x0) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111c3d, ⟨points060,List.mem_of_getElem? (i := 60) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,520,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage059 : ∀ pt ∈ points059, Checked Allowed pt := by
  simp only [points059, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111b7a, checked_p111b81, checked_p111b89, checked_p111b91, checked_p111b9b, checked_p111b9e, checked_p111ba6, checked_p111baa, checked_p111bb2, checked_p111bb6, checked_p111bbe, checked_p111bc2, checked_p111bca, checked_p111bce, checked_p111bd3, checked_p111bd7, checked_p111bdc, checked_p111bdf, checked_p111be7, checked_p111beb, checked_p111bf0, checked_p111bf5, checked_p111bfa, checked_p111bfe, checked_p111c06, checked_p111c0a, checked_p111c12, checked_p111c15, checked_p111c19, checked_p111c21, checked_p111c29, checked_p111c31⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
