-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page033
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page034

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111e4f : Checked Allowed p111e4f := by
  apply Checked.row row111e4f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((leaR64Effect 0x111e4f 7 (.sib 4 none 0 (.d8 0x30))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111e54, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 7),(.relative .stack 360))]) (c := (Changes.mk [7] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 360#64
        have upd : (t.GPR[gprIndex 7] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 48#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e54 : Checked Allowed p111e54 := by
  apply Checked.row row111e54
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((leaR64Effect 0x111e54 6 (.sib 4 none 0 (.d32 0xb0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111e5c, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 6),(.relative .stack 488))]) (c := (Changes.mk [6] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 6] : BitVec 64) = Area.stack.base s + 488#64
        have upd : (t.GPR[gprIndex 6] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 176#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e5c : Checked Allowed p111e5c := by
  apply Checked.row row111e5c
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((leaR64Effect 0x111e5c 2 (.sib 4 none 0 (.d32 0xd8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111e64, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 2),(.relative .stack 528))]) (c := (Changes.mk [2] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 528#64
        have upd : (t.GPR[gprIndex 2] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 216#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e64 : Checked Allowed p111e64 := by
  apply Checked.row row111e64
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x111e64 1 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111e67, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e67 : Checked Allowed p111e67 := by
  apply Checked.row row111e67
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((movR64R64Effect 0x111e67 8 12) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111e6a, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e6a : Checked Allowed p111e6a := by
  apply Checked.row row111e6a
  ·
    apply OperandAt.region .stack 316 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 4#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x4)) (0x111e6a + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 316#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 4#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [14] none).writes s (((movR32M32Effect 0x111e6a 14 (.sib 4 none 0 (.d8 0x4))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [14]; decide)
    refine ⟨p111e6f, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [14] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e6f : Checked Allowed p111e6f := by
  apply Checked.row row111e6f
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [9] none).writes s (((movR32R32Effect 0x111e6f 3 9 14) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111e72, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e72 : Checked Allowed p111e72 := by
  apply Checked.row row111e72
  ·
    apply OperandAt.region .stack 304 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : (.push : Address).eval r = Area.stack.base s + 304#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      simp only [Address.eval, stackPtr, pushAddr, vrsp, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have writes : (Changes.mk [4] (some ⟨.stack,304,8⟩)).writes s (((pushR64Effect 0x111e72 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111e74, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 304))]) (c := (Changes.mk [4] (some ⟨.stack,304,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e74 : Checked Allowed p111e74 := by
  apply Checked.row row111e74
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
    have writes : (Changes.mk [4] (some ⟨.stack,296,8⟩)).writes s (((pushR64Effect 0x111e74 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111e75, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 296),(.relative .modulus 0)),((.reg 4),(.relative .stack 296))]) (c := (Changes.mk [4] (some ⟨.stack,296,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 296#64) 64 = Area.modulus.base s + 0#64
          have upd : memLoad t.external ((.push : Address).eval r) 64 = (r.GPR[gprIndex 3] : BitVec 64) := held.writes.2
          rw [loc] at upd
          have vrbx : (r.GPR[gprIndex 3] : BitVec 64) = Area.modulus.base s + 0#64 := old ((.reg 3),(.relative .modulus 0)) (by decide)
          exact upd.trans vrbx
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e75 : Checked Allowed p111e75 := by
  apply Checked.row row111e75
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
    have writes : (Changes.mk [4] (some ⟨.stack,288,8⟩)).writes s (((callEffect (fun _ => 0x1116c0) 0x111e7a) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c0_111e7a, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 288),(.literal 0x111e7a)),((.reg 4),(.relative .stack 288))]) (c := (Changes.mk [4] (some ⟨.stack,288,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 288#64) 64 = 0x111e7a
          have upd : memLoad t.external ((.push : Address).eval r) 64 = 0x111e7a := held.writes.2
          rw [loc] at upd
          exact upd
        ·
          change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 288#64
          have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.sub (r.GPR[gprIndex 4] : BitVec 64) 8#64 := held.writes.1
          have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
          rw [upd,vrsp]
          first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e7a : Checked Allowed p111e7a := by
  apply Checked.row row111e7a
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x111e7a 4 0x10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p111e7e, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 4),(.relative .stack 312))]) (c := (Changes.mk [4] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64
        have upd : (t.GPR[gprIndex 4] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 16#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 296#64 := old ((.reg 4),(.relative .stack 296)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e7e : Checked Allowed p111e7e := by
  apply Checked.row row111e7e
  ·
    apply OperandAt.region .stack 352 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x28)) (0x111e7e + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 352#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 40#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111e7e 0 (.sib 4 none 0 (.d8 0x28))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111e83, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e83 : Checked Allowed p111e83 := by
  apply Checked.row row111e83
  ·
    apply OperandAt.region .stack 520 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 208#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xd0)) (0x111e83 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 520#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 208#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,520,8⟩)).writes s (((movM64R64Effect 0x111e83 0 (.sib 4 none 0 (.d32 0xd0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111e8b, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,520,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e8b : Checked Allowed p111e8b := by
  apply Checked.row row111e8b
  ·
    apply OperandAt.region .stack 344 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x20)) (0x111e8b + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 344#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 32#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111e8b 0 (.sib 4 none 0 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111e90, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e90 : Checked Allowed p111e90 := by
  apply Checked.row row111e90
  ·
    apply OperandAt.region .stack 512 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 200#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xc8)) (0x111e90 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 512#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 200#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,512,8⟩)).writes s (((movM64R64Effect 0x111e90 0 (.sib 4 none 0 (.d32 0xc8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111e98, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,512,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e98 : Checked Allowed p111e98 := by
  apply Checked.row row111e98
  ·
    apply OperandAt.region .stack 336 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x18)) (0x111e98 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 336#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 24#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111e98 0 (.sib 4 none 0 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111e9d, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e9d : Checked Allowed p111e9d := by
  apply Checked.row row111e9d
  ·
    apply OperandAt.region .stack 504 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 192#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xc0)) (0x111e9d + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 504#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 192#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,504,8⟩)).writes s (((movM64R64Effect 0x111e9d 0 (.sib 4 none 0 (.d32 0xc0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111ea5, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,504,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ea5 : Checked Allowed p111ea5 := by
  apply Checked.row row111ea5
  ·
    apply OperandAt.region .stack 320 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x8)) (0x111ea5 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 320#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 8#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111ea5 0 (.sib 4 none 0 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111eaa, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111eaa : Checked Allowed p111eaa := by
  apply Checked.row row111eaa
  ·
    apply OperandAt.region .stack 328 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x10)) (0x111eaa + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 328#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 16#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x111eaa 1 (.sib 4 none 0 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111eaf, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111eaf : Checked Allowed p111eaf := by
  apply Checked.row row111eaf
  ·
    apply OperandAt.region .stack 496 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 184#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xb8)) (0x111eaf + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 496#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 184#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,496,8⟩)).writes s (((movM64R64Effect 0x111eaf 1 (.sib 4 none 0 (.d32 0xb8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111eb7, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,496,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111eb7 : Checked Allowed p111eb7 := by
  apply Checked.row row111eb7
  ·
    apply OperandAt.region .stack 488 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 176#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xb0)) (0x111eb7 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 488#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 176#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,488,8⟩)).writes s (((movM64R64Effect 0x111eb7 0 (.sib 4 none 0 (.d32 0xb0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111ebf, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,488,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ebf : Checked Allowed p111ebf := by
  apply Checked.row row111ebf
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((leaR64Effect 0x111ebf 2 (.sib 4 none 0 (.d8 0x30))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111ec4, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 2),(.relative .stack 360))]) (c := (Changes.mk [2] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64
        have upd : (t.GPR[gprIndex 2] : BitVec 64) = BitVec.add (r.GPR[gprIndex 4] : BitVec 64) 48#64 := held.writes
        have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
        rw [upd,vrsp]
        first | exact offsetAdd _ rfl | exact offsetSub _ rfl | rfl
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ec4 : Checked Allowed p111ec4 := by
  apply Checked.row row111ec4
  ·
    apply OperandAt.region .stack 360 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 .none) (0x111ec4 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 360#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111ec4 0 (.base 2 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111ec7, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ec7 : Checked Allowed p111ec7 := by
  apply Checked.row row111ec7
  ·
    apply OperandAt.region .stack 368 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x8)) (0x111ec7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 368#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x111ec7 1 (.base 2 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111ecb, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ecb : Checked Allowed p111ecb := by
  apply Checked.row row111ecb
  ·
    apply OperandAt.region .stack 528 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 216#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xd8)) (0x111ecb + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 528#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 216#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,528,8⟩)).writes s (((movM64R64Effect 0x111ecb 0 (.sib 4 none 0 (.d32 0xd8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111ed3, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,528,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ed3 : Checked Allowed p111ed3 := by
  apply Checked.row row111ed3
  ·
    apply OperandAt.region .stack 536 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 224#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xe0)) (0x111ed3 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 536#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 224#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,536,8⟩)).writes s (((movM64R64Effect 0x111ed3 1 (.sib 4 none 0 (.d32 0xe0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111edb, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 26) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,536,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111edb : Checked Allowed p111edb := by
  apply Checked.row row111edb
  ·
    apply OperandAt.region .stack 376 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x10)) (0x111edb + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 376#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111edb 0 (.base 2 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111edf, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111edf : Checked Allowed p111edf := by
  apply Checked.row row111edf
  ·
    apply OperandAt.region .stack 544 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 232#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xe8)) (0x111edf + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 544#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 232#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,544,8⟩)).writes s (((movM64R64Effect 0x111edf 0 (.sib 4 none 0 (.d32 0xe8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111ee7, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,544,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ee7 : Checked Allowed p111ee7 := by
  apply Checked.row row111ee7
  ·
    apply OperandAt.region .stack 384 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x18)) (0x111ee7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 384#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111ee7 0 (.base 2 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111eeb, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111eeb : Checked Allowed p111eeb := by
  apply Checked.row row111eeb
  ·
    apply OperandAt.region .stack 552 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 240#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xf0)) (0x111eeb + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 552#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 240#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,552,8⟩)).writes s (((movM64R64Effect 0x111eeb 0 (.sib 4 none 0 (.d32 0xf0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111ef3, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,552,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ef3 : Checked Allowed p111ef3 := by
  apply Checked.row row111ef3
  ·
    apply OperandAt.region .stack 392 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 32#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x20)) (0x111ef3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 392#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 32#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111ef3 0 (.base 2 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111ef7, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ef7 : Checked Allowed p111ef7 := by
  apply Checked.row row111ef7
  ·
    apply OperandAt.region .stack 560 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 248#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xf8)) (0x111ef7 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 560#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 248#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,560,8⟩)).writes s (((movM64R64Effect 0x111ef7 0 (.sib 4 none 0 (.d32 0xf8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111eff, ⟨points064,List.mem_of_getElem? (i := 64) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,560,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage063 : ∀ pt ∈ points063, Checked Allowed pt := by
  simp only [points063, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111e4f, checked_p111e54, checked_p111e5c, checked_p111e64, checked_p111e67, checked_p111e6a, checked_p111e6f, checked_p111e72, checked_p111e74, checked_p111e75, checked_p111e7a, checked_p111e7e, checked_p111e83, checked_p111e8b, checked_p111e90, checked_p111e98, checked_p111e9d, checked_p111ea5, checked_p111eaa, checked_p111eaf, checked_p111eb7, checked_p111ebf, checked_p111ec4, checked_p111ec7, checked_p111ecb, checked_p111ed3, checked_p111edb, checked_p111edf, checked_p111ee7, checked_p111eeb, checked_p111ef3, checked_p111ef7⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
