-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Graph
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Transfer
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page031
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page032
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Rows.Page033

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
theorem checked_p111da0 : Checked Allowed p111da0 := by
  apply Checked.row row111da0
  ·
    apply OperandAt.region .stack 360 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 .none) (0x111da0 + BitVec.ofNat 64 3)) : Address).eval r = Area.stack.base s + 360#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 0#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111da0 0 (.base 2 .none)) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111da3, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 1) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111da3 : Checked Allowed p111da3 := by
  apply Checked.row row111da3
  ·
    apply OperandAt.region .stack 368 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x8)) (0x111da3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 368#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 8#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x111da3 1 (.base 2 (.d8 0x8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111da7, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 2) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111da7 : Checked Allowed p111da7 := by
  apply Checked.row row111da7
  ·
    apply OperandAt.region .stack 448 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 136#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x88)) (0x111da7 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 448#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 136#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,448,8⟩)).writes s (((movM64R64Effect 0x111da7 0 (.sib 4 none 0 (.d32 0x88))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111daf, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 3) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,448,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111daf : Checked Allowed p111daf := by
  apply Checked.row row111daf
  ·
    apply OperandAt.region .stack 456 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 144#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x90)) (0x111daf + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 456#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 144#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,456,8⟩)).writes s (((movM64R64Effect 0x111daf 1 (.sib 4 none 0 (.d32 0x90))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111db7, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 4) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,456,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111db7 : Checked Allowed p111db7 := by
  apply Checked.row row111db7
  ·
    apply OperandAt.region .stack 376 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x10)) (0x111db7 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 376#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 16#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111db7 0 (.base 2 (.d8 0x10))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111dbb, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 5) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111dbb : Checked Allowed p111dbb := by
  apply Checked.row row111dbb
  ·
    apply OperandAt.region .stack 464 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 152#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x98)) (0x111dbb + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 464#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 152#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,464,8⟩)).writes s (((movM64R64Effect 0x111dbb 0 (.sib 4 none 0 (.d32 0x98))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111dc3, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 6) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,464,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111dc3 : Checked Allowed p111dc3 := by
  apply Checked.row row111dc3
  ·
    apply OperandAt.region .stack 384 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x18)) (0x111dc3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 384#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 24#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111dc3 0 (.base 2 (.d8 0x18))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111dc7, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 7) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111dc7 : Checked Allowed p111dc7 := by
  apply Checked.row row111dc7
  ·
    apply OperandAt.region .stack 472 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 160#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xa0)) (0x111dc7 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 472#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 160#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,472,8⟩)).writes s (((movM64R64Effect 0x111dc7 0 (.sib 4 none 0 (.d32 0xa0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111dcf, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 8) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,472,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111dcf : Checked Allowed p111dcf := by
  apply Checked.row row111dcf
  ·
    apply OperandAt.region .stack 392 (by decide) (by decide)
    · intro s r old
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 32#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.base 2 (.d8 0x20)) (0x111dcf + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 392#64 := by
      have vrdx : (r.GPR[gprIndex 2] : BitVec 64) = Area.stack.base s + 360#64 := old ((.reg 2),(.relative .stack 360)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 2]) 32#64 = _
      rw [vrdx]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111dcf 0 (.base 2 (.d8 0x20))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111dd3, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 9) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111dd3 : Checked Allowed p111dd3 := by
  apply Checked.row row111dd3
  ·
    apply OperandAt.region .stack 480 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 168#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0xa8)) (0x111dd3 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 480#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 168#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,480,8⟩)).writes s (((movM64R64Effect 0x111dd3 0 (.sib 4 none 0 (.d32 0xa8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111ddb, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 10) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,480,8⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111ddb : Checked Allowed p111ddb := by
  apply Checked.row row111ddb
  ·
    apply OperandAt.region .stack 640 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 328#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x148)) (0x111ddb + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 640#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 328#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111ddb 0 (.sib 4 none 0 (.d32 0x148))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111de3, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 11) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111de3 : Checked Allowed p111de3 := by
  apply Checked.row row111de3
  ·
    apply OperandAt.region .stack 315 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x3)) (0x111de3 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 315#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,315,1⟩)).writes s (((movM8R8Effect 0x111de3 4 0 (.sib 4 none 0 (.d8 0x3))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111de7, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 12) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,315,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111de7 : Checked Allowed p111de7 := by
  apply Checked.row row111de7
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [0] none).writes s (((leaR64Effect 0x111de7 0 (.sib 4 none 0 (.d8 0x3))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111dec, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 13) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111dec : Checked Allowed p111dec := by
  apply Checked.row row111dec
  ·
    apply OperandAt.region .stack 624 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 312#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x138)) (0x111dec + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 624#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 312#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [1] none).writes s (((movR64M64Effect 0x111dec 1 (.sib 4 none 0 (.d32 0x138))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111df4, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111df4 : Checked Allowed p111df4 := by
  apply Checked.row row111df4
  ·
    apply OperandAt.region .stack 315 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x3)) (0x111df4 + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 315#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,315,1⟩)).writes s (((movM8R8Effect 0x111df4 4 1 (.sib 4 none 0 (.d8 0x3))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111df8, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 15) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,315,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111df8 : Checked Allowed p111df8 := by
  apply Checked.row row111df8
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [7] none).writes s (((movR64R64Effect 0x111df8 7 13) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [7]; decide)
    refine ⟨p111dfb, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 16) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 7),(.relative .stack 320))]) (c := (Changes.mk [7] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 7] : BitVec 64) = Area.stack.base s + 320#64
        have vr13 : (r.GPR[gprIndex 13] : BitVec 64) = Area.stack.base s + 320#64 := old ((.reg 13),(.relative .stack 320)) (by decide)
        exact Eq.trans (show (t.GPR[gprIndex 7] : BitVec 64) = (r.GPR[gprIndex 13] : BitVec 64) from held.writes) vr13
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111dfb : Checked Allowed p111dfb := by
  apply Checked.row row111dfb
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [6] none).writes s (((leaR64Effect 0x111dfb 6 (.sib 4 none 0 (.d32 0xb0))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [6]; decide)
    refine ⟨p111e03, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 17) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p111e03 : Checked Allowed p111e03 := by
  apply Checked.row row111e03
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [2] none).writes s (((leaR64Effect 0x111e03 2 (.sib 4 none 0 (.d32 0xd8))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [2]; decide)
    refine ⟨p111e0b, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 18) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p111e0b : Checked Allowed p111e0b := by
  apply Checked.row row111e0b
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((movR64R64Effect 0x111e0b 1 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111e0e, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 19) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e0e : Checked Allowed p111e0e := by
  apply Checked.row row111e0e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [8] none).writes s (((movR64R64Effect 0x111e0e 8 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [8]; decide)
    refine ⟨p111e11, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 20) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [8] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e11 : Checked Allowed p111e11 := by
  apply Checked.row row111e11
  ·
    apply OperandAt.region .stack 316 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 4#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x4)) (0x111e11 + BitVec.ofNat 64 5)) : Address).eval r = Area.stack.base s + 316#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 4#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [9] none).writes s (((movR32M32Effect 0x111e11 9 (.sib 4 none 0 (.d8 0x4))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [9]; decide)
    refine ⟨p111e16, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 21) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [9] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e16 : Checked Allowed p111e16 := by
  apply Checked.row row111e16
  ·
    apply OperandAt.region .stack 608 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 296#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x128)) (0x111e16 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 608#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 296#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [15] none).writes s (((movR64M64Effect 0x111e16 15 (.sib 4 none 0 (.d32 0x128))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [15]; decide)
    refine ⟨p111e1e, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 22) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [15] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e1e : Checked Allowed p111e1e := by
  apply Checked.row row111e1e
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
    have writes : (Changes.mk [4] (some ⟨.stack,304,8⟩)).writes s (((pushR64Effect 0x111e1e 2 15) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111e20, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 23) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p111e20 : Checked Allowed p111e20 := by
  apply Checked.row row111e20
  ·
    apply OperandAt.region .stack 440 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 136#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x88)) (0x111e20 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 440#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 304#64 := old ((.reg 4),(.relative .stack 304)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 136#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [3] none).writes s (((movR64M64Effect 0x111e20 3 (.sib 4 none 0 (.d32 0x88))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [3]; decide)
    refine ⟨p111e28, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 24) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.reg 3),(.relative .modulus 0))]) (c := (Changes.mk [3] none)) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl

        change (t.GPR[gprIndex 3] : BitVec 64) = Area.modulus.base s + 0#64
        have upd : (t.GPR[gprIndex 3] : BitVec 64) = memLoad r.external (((.operand (.sib 4 none 0 (.d32 0x88)) (0x111e20 + BitVec.ofNat 64 8)) : Address).eval r) 64 := held.writes
        rw [loc] at upd
        have w440 : memLoad r.external (Area.stack.base s + 440#64) 64 = Area.modulus.base s + 0#64 := old ((.slot 440),(.relative .modulus 0)) (by decide)
        exact upd.trans w440
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e28 : Checked Allowed p111e28 := by
  apply Checked.row row111e28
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
    have writes : (Changes.mk [4] (some ⟨.stack,296,8⟩)).writes s (((pushR64Effect 0x111e28 1 3) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p111e29, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 25) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p111e29 : Checked Allowed p111e29 := by
  apply Checked.row row111e29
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
    have writes : (Changes.mk [4] (some ⟨.stack,288,8⟩)).writes s (((callEffect (fun _ => 0x1116c0) 0x111e2e) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide) | exact ⟨_,rfl,loc,by change 64/8 = 8; decide⟩
    refine ⟨p1116c0_111e2e, ⟨points038,List.mem_of_getElem? (i := 38) rfl,List.mem_of_getElem? (i := 14) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := [((.slot 288),(.literal 0x111e2e)),((.reg 4),(.relative .stack 288))]) (c := (Changes.mk [4] (some ⟨.stack,288,8⟩))) pre held writes old
      · intro f member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        ·
          change memLoad t.external (Area.stack.base s + 288#64) 64 = 0x111e2e
          have upd : memLoad t.external ((.push : Address).eval r) 64 = 0x111e2e := held.writes.2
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

theorem checked_p111e2e : Checked Allowed p111e2e := by
  apply Checked.row row111e2e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [4] none).writes s (((addR64Imm8Effect 0x111e2e 4 0x10) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [4]; decide)
    refine ⟨p111e32, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 27) rfl⟩, ?_, ?_, ?_⟩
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

theorem checked_p111e32 : Checked Allowed p111e32 := by
  apply Checked.row row111e32
  ·
    apply OperandAt.region .stack 632 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 320#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x140)) (0x111e32 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 632#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 320#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111e32 0 (.sib 4 none 0 (.d32 0x140))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111e3a, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 28) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e3a : Checked Allowed p111e3a := by
  apply Checked.row row111e3a
  ·
    apply OperandAt.region .stack 315 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x3)) (0x111e3a + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 315#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,315,1⟩)).writes s (((movM8R8Effect 0x111e3a 4 0 (.sib 4 none 0 (.d8 0x3))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111e3e, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 29) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,315,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e3e : Checked Allowed p111e3e := by
  apply Checked.row row111e3e
  ·
    exact .plain _
  · intro s r t b pre old held
    have writes : (Changes.mk [1] none).writes s (((leaR64Effect 0x111e3e 1 (.sib 4 none 0 (.d8 0x3))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [1]; decide)
    refine ⟨p111e43, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 30) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [1] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e43 : Checked Allowed p111e43 := by
  apply Checked.row row111e43
  ·
    apply OperandAt.region .stack 616 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 304#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d32 0x130)) (0x111e43 + BitVec.ofNat 64 8)) : Address).eval r = Area.stack.base s + 616#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 304#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [0] none).writes s (((movR64M64Effect 0x111e43 0 (.sib 4 none 0 (.d32 0x130))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ [0]; decide)
    refine ⟨p111e4b, ⟨points062,List.mem_of_getElem? (i := 62) rfl,List.mem_of_getElem? (i := 31) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [0] none)) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checked_p111e4b : Checked Allowed p111e4b := by
  apply Checked.row row111e4b
  ·
    apply OperandAt.region .stack 315 (by decide) (by decide)
    · intro s r old
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    · intro bad; cases bad
  · intro s r t b pre old held
    have loc : ((.operand (.sib 4 none 0 (.d8 0x3)) (0x111e4b + BitVec.ofNat 64 4)) : Address).eval r = Area.stack.base s + 315#64 := by
      have vrsp : (r.GPR[gprIndex 4] : BitVec 64) = Area.stack.base s + 312#64 := old ((.reg 4),(.relative .stack 312)) (by decide)
      change BitVec.add (BitVec.setWidth 64 r.GPR[gprIndex 4]) 3#64 = _
      rw [vrsp]
      first | exact offsetAdd _ rfl | rfl
    have writes : (Changes.mk [] (some ⟨.stack,315,1⟩)).writes s (((movM8R8Effect 0x111e4b 4 0 (.sib 4 none 0 (.d8 0x3))) r).writes) := by
      repeat' apply And.intro
      all_goals first | exact True.intro | (change (_ : BitVec 5) ∈ []; decide) | exact ⟨_,rfl,loc,by change 8/8 = 1; decide⟩
    refine ⟨p111e4f, ⟨points063,List.mem_of_getElem? (i := 63) rfl,List.mem_of_getElem? (i := 0) rfl⟩, ?_, ?_, ?_⟩
    ·
      exact held.rip
    ·
      apply Facts.transfer (added := []) (c := (Changes.mk [] (some ⟨.stack,315,1⟩))) pre held writes old
      · intro f h; cases h
      · decide
    · first | exact fun _ h => h | exact fun _ h => h.elim | intro f h; cases f <;> simp_all [Flags.live]

theorem checkedPage062 : ∀ pt ∈ points062, Checked Allowed pt := by
  simp only [points062, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_p111da0, checked_p111da3, checked_p111da7, checked_p111daf, checked_p111db7, checked_p111dbb, checked_p111dc3, checked_p111dc7, checked_p111dcf, checked_p111dd3, checked_p111ddb, checked_p111de3, checked_p111de7, checked_p111dec, checked_p111df4, checked_p111df8, checked_p111dfb, checked_p111e03, checked_p111e0b, checked_p111e0e, checked_p111e11, checked_p111e16, checked_p111e1e, checked_p111e20, checked_p111e28, checked_p111e29, checked_p111e2e, checked_p111e32, checked_p111e3a, checked_p111e3e, checked_p111e43, checked_p111e4b⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
