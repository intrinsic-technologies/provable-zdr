import ProvableZdr.Mallocng.NontrivialFree
import ProvableZdr.Mallocng.WFRelease

/-!
# `nontrivial_free`: the release path

Blocks 14–67 of `nontrivial_free` in the shared image: `okay_to_free` (14–37), `dequeue` and
`activate_group` (39–41, 52–58), `free_group` (42–49, 59–65) and `free_meta` (50, 51, 66). The
runs end in `NtfRel.releaseMapped` or `releaseNested`, or, when `okay_to_free` keeps the last group
of a bouncing class, in `NtfRel.orOnly`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

namespace Ntf

/-! ## RIP-relative addresses -/

theorem pc67 : place_nontrivial_free.pc Fn.nontrivial_free.code 67 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 1) = sizeClassesAddr := by
  decide +kernel

theorem pc77 : place_nontrivial_free.pc Fn.nontrivial_free.code 77 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 2) = ctxAddr := by
  decide +kernel

theorem pc84 : place_nontrivial_free.pc Fn.nontrivial_free.code 84 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 3) = ctxAddr := by
  decide +kernel

theorem pc90 : place_nontrivial_free.pc Fn.nontrivial_free.code 90 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 4) = ctxAddr := by
  decide +kernel

theorem pc118 : place_nontrivial_free.pc Fn.nontrivial_free.code 118 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 5) = ctxAddr := by
  decide +kernel

/-! ## Flags -/

theorem test_zf (x : BitVec 64) : (testFlags (x &&& x)).ZF.getD false = decide (x = 0) := by
  change ((x &&& x) == 0) = _
  rw [BitVec.and_self]; rfl

theorem freeable_byte : ∀ b : BitVec 8, b.toNat / 32 % 2 = 1 →
    ((BitVec.setWidth 32 b &&& 32) == 0) = false := by
  decide

theorem freeable_zf {w : BitVec 64} (h : w.toNat / 32 % 2 = 1) :
    (andFlags (BitVec.setWidth 32 (w.setWidth 8) &&& 32)).ZF.getD false = false := by
  change ((BitVec.setWidth 32 (w.setWidth 8) &&& 32) == 0) = false
  apply freeable_byte
  rw [BitVec.toNat_setWidth]; omega

theorem small_byte_zero : ∀ k, k < 32 →
    ((BitVec.setWidth 8 (BitVec.ofNat 64 k) &&& BitVec.setWidth 8 (BitVec.ofNat 64 k)) == 0) =
      decide (k = 0) := by
  decide

theorem lastIdx_zero_flag {k : Nat} (hk : k < 32) :
    (testFlags (BitVec.setWidth 8 (BitVec.ofNat 64 k) &&& BitVec.setWidth 8 (BitVec.ofNat 64 k))).ZF.getD
      false = decide (k = 0) := by
  change ((BitVec.setWidth 8 (BitVec.ofNat 64 k) &&& BitVec.setWidth 8 (BitVec.ofNat 64 k)) == 0) = _
  exact small_byte_zero k hk

theorem maplen_flag (w : BitVec 64) :
    ((cmpSpec w 4095).CF || (cmpSpec w 4095).ZF) = decide (w.toNat / 4096 = 0) := by
  rw [X86Proofs.Refine.cmpSpec_CF, cmpSpec_ZF]
  by_cases h : w = 4095
  · subst h; decide
  · have h' : w.toNat ≠ 4095 := fun h' => h (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
    have hb : (w == 4095) = false := by simpa using h
    rw [hb, Bool.or_false]
    apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]
    have : (4095 : BitVec 64).toNat = 4095 := rfl
    rw [this]; omega

theorem sc_gt47_flag {sc : Nat} (hsc : sc < 64) :
    (!((cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) 47).ZF ||
      (cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) 47).SF !=
        (cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) 47).OF)) = decide (47 < sc) := by
  rw [GetMeta.jle_small (by rw [GetMeta.small_32 (by omega)]; omega) (by decide),
    GetMeta.small_32 (show sc < 2 ^ 31 by omega)]
  apply Bool.eq_iff_iff.2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    show (47 : BitVec 32).toNat = 47 from rfl]
  omega

/-! ## `okay_to_free` (blocks 14–37) -/

theorem b14_step (v : Regs) (m : KernelData) {w : BitVec 64}
    (h8 : Value.get 64 v[8] = BitVec.setWidth 64 (w.setWidth 8)) (hfr : w.toNat / 32 % 2 = 1) :
    ∃ v', (atBlock 14 Fn.nontrivial_free.b14 v m).blockStep image =
        .next (atBlock 15 Fn.nontrivial_free.b15 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b14_eval]
  simp only [h8, s8_64_32, freeable_zf hfr, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b15_step (v : Regs) (m : KernelData) {ga nx : BitVec 64} {sc : Nat}
    (h3 : Value.get 64 v[3] = ga) (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc) (hsc : sc < 64)
    (hr : Readable m (ga + 8) 8) (hl : memLoad m (ga + 8) 64 = nx) :
    ∃ v', (atBlock 15 Fn.nontrivial_free.b15 v m).blockStep image =
        .next (if 47 < sc then atBlock 37 Fn.nontrivial_free.b37 v' m
          else atBlock 16 Fn.nontrivial_free.b16 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[10] = v[10] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[9] = nx := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b15_eval]
  simp only [h3, h0, hr, hl, sc_gt47_flag hsc, ↓reduceIte]
  by_cases hc : 47 < sc
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      BitVec.setWidth_eq _⟩

theorem b16_step (v : Regs) (m : KernelData) {ga wd : BitVec 64} {k : Nat}
    (h3 : Value.get 64 v[3] = ga) (h1 : Value.get 64 v[1] = BitVec.ofNat 64 k) (hk : k < 32)
    (hr : Readable m (ga + 32) 8) (hl : memLoad m (ga + 32) 64 = wd) :
    ∃ v', (atBlock 16 Fn.nontrivial_free.b16 v m).blockStep image =
        .next (if k = 0 then atBlock 17 Fn.nontrivial_free.b17 v' m
          else atBlock 21 Fn.nontrivial_free.b21 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[2] = wd := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b16_eval]
  simp only [h3, h1, hr, hl, lastIdx_zero_flag hk, ↓reduceIte]
  by_cases hc : k = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      Bool.not_false]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      BitVec.setWidth_eq _⟩

theorem b17_step (v : Regs) (m : KernelData) {wd : BitVec 64} (h2 : Value.get 64 v[2] = wd) :
    ∃ v', (atBlock 17 Fn.nontrivial_free.b17 v m).blockStep image =
        .next (if wd.toNat / 4096 = 0 then atBlock 35 Fn.nontrivial_free.b35 v' m
          else atBlock 18 Fn.nontrivial_free.b18 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b17_eval]
  simp only [h2, maplen_flag]
  by_cases hc : wd.toNat / 4096 = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b21_step (v : Regs) (m : KernelData) {wd : BitVec 64} (h2 : Value.get 64 v[2] = wd) :
    ∃ v', (atBlock 21 Fn.nontrivial_free.b21 v m).blockStep image =
        .next (if wd.toNat / 4096 = 0 then atBlock 35 Fn.nontrivial_free.b35 v' m
          else atBlock 22 Fn.nontrivial_free.b22 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b21_eval]
  simp only [h2, maplen_flag]
  by_cases hc : wd.toNat / 4096 = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b19_step (v : Regs) (m : KernelData) {nx : BitVec 64} (h9 : Value.get 64 v[9] = nx) :
    ∃ v', (atBlock 19 Fn.nontrivial_free.b19 v m).blockStep image =
        .next (if nx = 0 then atBlock 20 Fn.nontrivial_free.b20 v' m
          else atBlock 39 Fn.nontrivial_free.b39 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b19_eval]
  simp only [h9, test_zf]
  by_cases hc : nx = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      Bool.not_false]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b20_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 20 Fn.nontrivial_free.b20 v m).blockStep image =
        .next (atBlock 44 Fn.nontrivial_free.b44 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[8] = ctxAddr := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b20_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (BitVec.setWidth_eq _).trans pc77⟩

theorem b22_step (v : Regs) (m : KernelData) {sc : Nat} (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc)
    (hsc : sc < 48) :
    ∃ v', (atBlock 22 Fn.nontrivial_free.b22 v m).blockStep image =
        .next (atBlock 23 Fn.nontrivial_free.b23 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[2] = BitVec.ofNat 64 sc := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b22_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (BitVec.setWidth_eq _).trans (by rw [h0]; exact sext_sc hsc)⟩

theorem b23_step (v : Regs) (m : KernelData) {ga nx : BitVec 64} (h3 : Value.get 64 v[3] = ga)
    (h9 : Value.get 64 v[9] = nx) :
    ∃ v', (atBlock 23 Fn.nontrivial_free.b23 v m).blockStep image =
        .next (if ga = nx then atBlock 26 Fn.nontrivial_free.b26 v' m
          else atBlock 24 Fn.nontrivial_free.b24 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b23_eval]
  simp only [h3, h9, cmpSpec_ZF]
  by_cases hc : ga = nx
  all_goals
    simp only [hc, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr, ne_eq,
      not_false_eq_true, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b24_step (v : Regs) (m : KernelData) {nx : BitVec 64} (h9 : Value.get 64 v[9] = nx) :
    ∃ v', (atBlock 24 Fn.nontrivial_free.b24 v m).blockStep image =
        .next (if nx = 0 then atBlock 44 Fn.nontrivial_free.b44 v' m
          else atBlock 25 Fn.nontrivial_free.b25 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[8] = ctxAddr := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b24_eval]
  simp only [h9, test_zf]
  by_cases hc : nx = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (BitVec.setWidth_eq _).trans pc84⟩

theorem b35_step (v : Regs) (m : KernelData) {nx : BitVec 64} {sc : Nat}
    (h9 : Value.get 64 v[9] = nx) (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc) (hsc : sc < 48) :
    ∃ v', (atBlock 35 Fn.nontrivial_free.b35 v m).blockStep image =
        .next (if nx = 0 then atBlock 36 Fn.nontrivial_free.b36 v' m
          else atBlock 39 Fn.nontrivial_free.b39 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[2] = BitVec.ofNat 64 sc := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b35_eval]
  simp only [h9, test_zf]
  by_cases hc : nx = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      Bool.not_false]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (BitVec.setWidth_eq _).trans (by rw [h0]; exact sext_sc hsc)⟩

theorem b36_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 36 Fn.nontrivial_free.b36 v m).blockStep image =
        .next (atBlock 20 Fn.nontrivial_free.b20 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b36_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b37_step (v : Regs) (m : KernelData) {nx : BitVec 64} (h9 : Value.get 64 v[9] = nx)
    (hn : nx = 0) :
    ∃ v', (atBlock 37 Fn.nontrivial_free.b37 v m).blockStep image =
        .next (atBlock 45 Fn.nontrivial_free.b45 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b37_eval]
  simp only [h9, test_zf, hn, decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Constants of the `okay_to_free` heuristics, by cases on the class -/

theorem cls_val : ∀ sc, sc < 48 → BitVec.signExtend 64
    (BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 64 (sizeClass sc))) <<< 4) =
      BitVec.ofNat 64 (16 * sizeClass sc) := by
  decide

theorem cls_addr : ∀ sc, sc < 48 → sizeClassesAddr +
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) <<< 1 =
      sizeClassesAddr + BitVec.ofNat 64 (2 * sc) := by
  decide

theorem usage_addr : ∀ sc, sc < 48 → ctxAddr + BitVec.ofNat 64 sc <<< 3 + 464 =
    ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc) := by
  decide

theorem bounce_cond : ∀ sc, sc < 64 →
    ((cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7) 31).CF ||
      (cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7) 31).ZF) = decide (7 ≤ sc ∧ sc ≤ 38) := by
  decide

theorem bounce_addr : ∀ sc, sc < 48 → 7 ≤ sc → ctxAddr + cbwSpec 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7))) + 880 =
      ctxAddr + BitVec.ofNat 64 (0x370 + (sc - 7)) := by
  decide

theorem cnt_sx : ∀ k, k < 32 → BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k + 1)) =
    BitVec.ofNat 64 (k + 1) := by
  decide

theorem cnt_zx : ∀ k, k < 32 → BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k + 1)) =
    BitVec.ofNat 64 (k + 1) := by
  decide

theorem cnt9 : ∀ k, k < 32 → BitVec.ofNat 64 (k + 1) + BitVec.ofNat 64 (k + 1) <<< 3 =
    BitVec.ofNat 64 (9 * (k + 1)) := by
  decide

theorem cnt_cond : ∀ k, k < 32 →
    ((cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 (k + 1))) 19).ZF ||
      (cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 (k + 1))) 19).SF !=
        (cmpSpec (BitVec.setWidth 32 (BitVec.ofNat 64 (k + 1))) 19).OF) = decide (k + 1 ≤ 19) := by
  decide

theorem stride_toNat {wd : BitVec 64} (hm : wd.toNat / 4096 ≠ 0) :
    ((wd &&& 18446744073709547520) - 16).toNat = 4096 * (wd.toNat / 4096) - 16 := by
  have h1 := GetMeta.pageMask_toNat wd
  rw [show (18446744073709547520 : BitVec 64) = 0xfffffffffffff000 from rfl]
  rw [BitVec.toNat_sub, h1]
  have : 4096 * (wd.toNat / 4096) < 2 ^ 64 := by
    have := wd.isLt; omega
  rw [show (16 : BitVec 64).toNat = 16 from rfl]
  omega

/-! ### Blocks 18 and 25–34, 39 -/

theorem b18_step (v : Regs) (m : KernelData) {wd : BitVec 64} {sc : Nat}
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc) (h2 : Value.get 64 v[2] = wd) (hsc : sc < 48)
    (hm : wd.toNat / 4096 ≠ 0)
    (hr : Readable m (sizeClassesAddr + BitVec.ofNat 64 (2 * sc)) 2)
    (hl : memLoad m (sizeClassesAddr + BitVec.ofNat 64 (2 * sc)) 16 =
      BitVec.setWidth 16 (BitVec.ofNat 64 (sizeClass sc))) :
    ∃ v', (atBlock 18 Fn.nontrivial_free.b18 v m).blockStep image =
        .next (if 4096 * (wd.toNat / 4096) - 16 < 16 * sizeClass sc
          then atBlock 19 Fn.nontrivial_free.b19 v' m
          else atBlock 23 Fn.nontrivial_free.b23 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[7] = v[7] ∧
      v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] ∧ Value.get 64 v'[2] = BitVec.ofNat 64 sc := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b18_eval]
  simp only [h0, h2, pc67, cls_addr sc hsc, hr, hl, ↓reduceIte, cls_val sc hsc,
    X86Proofs.Refine.cmpSpec_CF, stride_toNat hm]
  have hcl : (BitVec.ofNat 64 (16 * sizeClass sc)).toNat = 16 * sizeClass sc := by
    rw [BitVec.toNat_ofNat]; have := GetMeta.sizeClass_le sc; omega
  simp only [hcl]
  by_cases hc : 4096 * (wd.toNat / 4096) - 16 < 16 * sizeClass sc
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (BitVec.setWidth_eq _).trans (sext_sc hsc)⟩

theorem b25_step (v : Regs) (m : KernelData) {sc : Nat} {act : BitVec 64}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (hr : Readable m (activeAddr sc) 8) (hl : memLoad m (activeAddr sc) 64 = act) :
    ∃ v', (atBlock 25 Fn.nontrivial_free.b25 v m).blockStep image =
        .next (atBlock 40 Fn.nontrivial_free.b40 v' m) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[0] = act := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b25_eval]
  simp only [h8, h2, activeAddr_b5 hsc, hr, hl, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem b26_step (v : Regs) (m : KernelData) {sc : Nat}
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc) (hsc : sc < 48) :
    ∃ v', (atBlock 26 Fn.nontrivial_free.b26 v m).blockStep image =
        .next (if 7 ≤ sc ∧ sc ≤ 38 then atBlock 29 Fn.nontrivial_free.b29 v' m
          else atBlock 27 Fn.nontrivial_free.b27 v' m) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[0] = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7) ∧
      Value.get 64 v'[8] = ctxAddr := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b26_eval]
  simp only [h0, bounce_cond sc (by omega)]
  by_cases hc : 7 ≤ sc ∧ sc ≤ 38
  all_goals
    first
    | simp only [decide_eq_true hc, ↓reduceIte, if_pos hc]
    | simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, if_neg hc]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _,
      (BitVec.setWidth_eq _).trans pc90⟩

theorem b27_step (v : Regs) (m : KernelData) {sc : Nat} {act : BitVec 64}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (hr : Readable m (activeAddr sc) 8) (hl : memLoad m (activeAddr sc) 64 = act) :
    ∃ v', (atBlock 27 Fn.nontrivial_free.b27 v m).blockStep image =
        .next (atBlock 28 Fn.nontrivial_free.b28 v' m) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[0] = act := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b27_eval]
  simp only [h8, h2, activeAddr_b5 hsc, hr, hl, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem b28_step (v : Regs) (m : KernelData) {sc : Nat}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (hw : Writable image.code m (activeAddr sc) 8) :
    ∃ v', (atBlock 28 Fn.nontrivial_free.b28 v m).blockStep image =
        .next (atBlock 41 Fn.nontrivial_free.b41 v' (memStore m (activeAddr sc) (0 : BitVec 64))) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b28_eval]
  simp only [h8, h2, activeAddr_b5 hsc, hw, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b29_step (v : Regs) (m : KernelData) {sc : Nat} {b : BitVec 8}
    (h8 : Value.get 64 v[8] = ctxAddr)
    (h0 : Value.get 64 v[0] = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7))
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hr : Readable m (ctxAddr + BitVec.ofNat 64 (0x370 + (sc - 7))) 1)
    (hl : memLoad m (ctxAddr + BitVec.ofNat 64 (0x370 + (sc - 7))) 8 = b) :
    ∃ v', (atBlock 29 Fn.nontrivial_free.b29 v m).blockStep image =
        .next (if b.toNat ≤ 99 then atBlock 27 Fn.nontrivial_free.b27 v' m
          else atBlock 30 Fn.nontrivial_free.b30 v' m) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b29_eval]
  simp only [h8, h0, bounce_addr sc hsc h7, hr, hl, ↓reduceIte, X86Proofs.Refine.cmpSpec_CF,
    cmpSpec_ZF]
  have hb : (decide (b.toNat < (99 : BitVec 8).toNat) || b == 99) = decide (b.toNat ≤ 99) := by
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      show (99 : BitVec 8).toNat = 99 from rfl]
    constructor
    · rintro (h | h)
      · omega
      · subst h; decide
    · intro h
      by_cases h' : b.toNat = 99
      · right; exact BitVec.eq_of_toNat_eq (by rw [h']; rfl)
      · left; omega
  rw [hb]
  by_cases hc : b.toNat ≤ 99
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b30_step (v : Regs) (m : KernelData) {sc k : Nat} {u : BitVec 64}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc)
    (h10 : Value.get 64 v[10] = BitVec.ofNat 64 k) (hsc : sc < 48) (hk : k < 32)
    (hr : Readable m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 8)
    (hl : memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64 = u) :
    ∃ v', (atBlock 30 Fn.nontrivial_free.b30 v m).blockStep image =
        .next (if u.toNat < 9 * (k + 1) then atBlock 32 Fn.nontrivial_free.b32 v' m
          else atBlock 31 Fn.nontrivial_free.b31 v' m) ∧
      NKeep v v' ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[1] = BitVec.ofNat 64 (k + 1) := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b30_eval]
  simp only [h8, h2, h10, usage_addr sc hsc, hr, hl, ↓reduceIte, cnt_sx k hk, cnt9 k hk,
    X86Proofs.Refine.cmpSpec_CF]
  have h9 : (BitVec.ofNat 64 (9 * (k + 1))).toNat = 9 * (k + 1) := by
    rw [BitVec.toNat_ofNat]; omega
  simp only [h9]
  by_cases hc : u.toNat < 9 * (k + 1)
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (BitVec.setWidth_eq _).trans (cnt_zx k hk)⟩

theorem b31_step (v : Regs) (m : KernelData) {k : Nat}
    (h1 : Value.get 64 v[1] = BitVec.ofNat 64 (k + 1)) (hk : k < 32) :
    ∃ v', (atBlock 31 Fn.nontrivial_free.b31 v m).blockStep image =
        .next (if k + 1 ≤ 19 then atBlock 27 Fn.nontrivial_free.b27 v' m
          else atBlock 32 Fn.nontrivial_free.b32 v' m) ∧
      NKeep v v' ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b31_eval]
  simp only [h1, cnt_cond k hk]
  by_cases hc : k + 1 ≤ 19
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b32_step (v : Regs) (m : KernelData) {mask : BitVec 32}
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 mask) :
    ∃ v', (atBlock 32 Fn.nontrivial_free.b32 v m).blockStep image =
        .next (if mask ≠ 0 then atBlock 12 Fn.nontrivial_free.b12 v' m
          else atBlock 33 Fn.nontrivial_free.b33 v' m) ∧
      NKeep v v' ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧
      v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[23] = v[23] := by
  have hm32 : BitVec.setWidth 32 (BitVec.setWidth 64 mask) = mask := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := mask.isLt; omega
  have hz : ((!(testFlags (BitVec.setWidth 32 (Value.get 64 v[7]) &&&
      BitVec.setWidth 32 (Value.get 64 v[7]))).ZF.getD false) = true) = (mask ≠ 0) := by
    change ((!((BitVec.setWidth 32 (Value.get 64 v[7]) &&& BitVec.setWidth 32 (Value.get 64 v[7]))
      == 0)) = true) = _
    rw [h7, BitVec.and_self, hm32]
    simp
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b32_eval]
  simp only [hz]
  by_cases hm : mask ≠ 0
  all_goals
    simp only [hm, ↓reduceIte, ne_eq, not_false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b33_step (v : Regs) (m : KernelData) {sc : Nat} {act nx : BitVec 64}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (h9 : Value.get 64 v[9] = nx) (hr : Readable m (activeAddr sc) 8)
    (hl : memLoad m (activeAddr sc) 64 = act) (he : act = nx) :
    ∃ v', (atBlock 33 Fn.nontrivial_free.b33 v m).blockStep image =
        .next (atBlock 34 Fn.nontrivial_free.b34 v' m) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b33_eval]
  simp only [h8, h2, h9, activeAddr_b5 hsc, hr, hl, he, cmpSpec_ZF, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem b34_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 34 Fn.nontrivial_free.b34 v m).blockStep image =
        .next (atBlock 12 Fn.nontrivial_free.b12 v' m) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b34_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem b39_step (v : Regs) (m : KernelData) {sc : Nat} {ga nx act : BitVec 64}
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (h3 : Value.get 64 v[3] = ga)
    (h9 : Value.get 64 v[9] = nx) (hsc : sc < 48)
    (hr : Readable m (activeAddr sc) 8) (hl : memLoad m (activeAddr sc) 64 = act) :
    ∃ v', (atBlock 39 Fn.nontrivial_free.b39 v m).blockStep image =
        .next (if ga = nx then atBlock 28 Fn.nontrivial_free.b28 v' m
          else atBlock 40 Fn.nontrivial_free.b40 v' m) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[0] = act ∧ Value.get 64 v'[8] = ctxAddr := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b39_eval]
  simp only [h2, h3, h9, pc118, activeAddr_b5 hsc, hr, hl, ↓reduceIte, cmpSpec_ZF]
  by_cases hc : ga = nx
  all_goals
    simp only [hc, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr, ne_eq,
      not_false_eq_true, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _,
      (BitVec.setWidth_eq _).trans pc118⟩

/-! ## `dequeue` and `activate_group` (blocks 40–44, 52–58) -/

theorem b40_step (v : Regs) (m : KernelData) {sc : Nat} {ga nx pv act : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (h9 : Value.get 64 v[9] = nx) (h8 : Value.get 64 v[8] = ctxAddr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (hr1 : Readable m ga 8) (hl1 : memLoad m ga 64 = pv) (hw1 : Writable image.code m (pv + 8) 8)
    (hr2 : Readable (memStore m (pv + 8) nx) ga 8) (hl2 : memLoad (memStore m (pv + 8) nx) ga 64 = pv)
    (hw2 : Writable image.code (memStore m (pv + 8) nx) nx 8)
    (hr3 : Readable (memStore (memStore m (pv + 8) nx) nx pv) (activeAddr sc) 8)
    (hl3 : memLoad (memStore (memStore m (pv + 8) nx) nx pv) (activeAddr sc) 64 = act) :
    ∃ v', (atBlock 40 Fn.nontrivial_free.b40 v m).blockStep image =
        .next (if ga = act then atBlock 52 Fn.nontrivial_free.b52 v'
            (memStore (memStore m (pv + 8) nx) nx pv)
          else atBlock 41 Fn.nontrivial_free.b41 v' (memStore (memStore m (pv + 8) nx) nx pv)) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[1] = BitVec.ofNat 64 sc + 10 := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b40_eval]
  simp only [h3, h9, h8, h2, activeAddr_b5 hsc, hr1, hl1, hw1, hr2, hl2, hw2, hr3, hl3,
    ↓reduceIte, cmpSpec_ZF]
  by_cases hc : ga = act
  all_goals
    simp only [hc, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr, ne_eq,
      not_false_eq_true, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem b52_step (v : Regs) (m : KernelData) {sc : Nat} {ga nx : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (h8 : Value.get 64 v[8] = ctxAddr)
    (h1 : Value.get 64 v[1] = BitVec.ofNat 64 sc + 10) (hsc : sc < 48)
    (hr : Readable m (ga + 8) 8) (hl : memLoad m (ga + 8) 64 = nx)
    (hw : Writable image.code m (activeAddr sc) 8) :
    ∃ v', (atBlock 52 Fn.nontrivial_free.b52 v m).blockStep image =
        .next (atBlock 41 Fn.nontrivial_free.b41 v' (memStore m (activeAddr sc) nx)) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b52_eval]
  simp only [h3, h8, h1, activeAddr_b10 hsc, hr, hl, hw, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b41_step (v : Regs) (m : KernelData) {ga act : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (h0 : Value.get 64 v[0] = act)
    (hw : Writable image.code m ga 16) :
    ∃ v', (atBlock 41 Fn.nontrivial_free.b41 v m).blockStep image =
        .next (if ga = act then atBlock 53 Fn.nontrivial_free.b53 v' (memStore m ga (0 : BitVec 128))
          else atBlock 42 Fn.nontrivial_free.b42 v' (memStore m ga (0 : BitVec 128))) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b41_eval]
  simp only [h3, h0, hw, ↓reduceIte, cmpSpec_ZF]
  by_cases hc : ga = act
  all_goals
    simp only [hc, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr, ne_eq,
      not_false_eq_true, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b53_step (v : Regs) (m : KernelData) {sc : Nat} {hd : BitVec 64}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (hr : Readable m (activeAddr sc) 8) (hl : memLoad m (activeAddr sc) 64 = hd) :
    ∃ v', (atBlock 53 Fn.nontrivial_free.b53 v m).blockStep image =
        .next (if hd = 0 then atBlock 42 Fn.nontrivial_free.b42 v' m
          else atBlock 54 Fn.nontrivial_free.b54 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[6] = hd := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b53_eval]
  simp only [h8, h2, activeAddr_b5 hsc, hr, hl, ↓reduceIte, test_zf]
  by_cases hc : hd = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem test32_zf (x : BitVec 32) : (testFlags (x &&& x)).ZF.getD false = decide (x = 0) := by
  change ((x &&& x) == 0) = _
  rw [BitVec.and_self]; rfl

theorem b54_step (v : Regs) (m : KernelData) {hd : BitVec 64}
    (h6 : Value.get 64 v[6] = hd) (hr : Readable m (hd + 24) 4) (hl : memLoad m (hd + 24) 32 = 0) :
    ∃ v', (atBlock 54 Fn.nontrivial_free.b54 v m).blockStep image =
        .next (atBlock 56 Fn.nontrivial_free.b56 v' m) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b54_eval]
  simp only [h6, hr, hl, ↓reduceIte, test32_zf, decide_true]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shiftCount32 (b : BitVec 8) : shiftCount 32 b = b.toNat % 32 := by
  unfold shiftCount; simp

theorem act_of_byte : ∀ b : BitVec 8, BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 ((2 : BitVec 32) <<< (b.toNat % 32)) - 1)) =
      BitVec.setWidth 64 ((2 : BitVec 32) <<< (b.toNat % 32) - 1) := by
  decide

theorem nact_of_byte : ∀ b : BitVec 8, BitVec.setWidth 64 (-((2 : BitVec 32) <<< (b.toNat % 32))) =
    BitVec.setWidth 64 (~~~((2 : BitVec 32) <<< (b.toNat % 32) - 1)) := by
  decide

theorem s8_64_8 (b : BitVec 8) : (b.setWidth 64).setWidth 8 = b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := b.isLt; omega

theorem b56_step (v : Regs) (m : KernelData) {hd gp : BitVec 64} {ab : BitVec 8}
    (h6 : Value.get 64 v[6] = hd) (hr1 : Readable m (hd + 16) 8) (hl1 : memLoad m (hd + 16) 64 = gp)
    (hr2 : Readable m (gp + 8) 1) (hl2 : memLoad m (gp + 8) 8 = ab) :
    ∃ v', (atBlock 56 Fn.nontrivial_free.b56 v m).blockStep image =
        .next (atBlock 57 Fn.nontrivial_free.b57 v' m) ∧
      NKeep v v' ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[8] = v[8] ∧
      v'[23] = v[23] ∧
      Value.get 64 v'[7] = BitVec.setWidth 64 (~~~((2 : BitVec 32) <<< (ab.toNat % 32) - 1)) ∧
      Value.get 64 v'[9] = hd + 28 ∧
      Value.get 64 v'[10] = BitVec.setWidth 64 ((2 : BitVec 32) <<< (ab.toNat % 32) - 1) := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b56_eval]
  simp only [h6, hr1, hl1, hr2, hl2, ↓reduceIte, shiftCount32]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    (BitVec.setWidth_eq _).trans (nact_of_byte ab), BitVec.setWidth_eq _,
    (BitVec.setWidth_eq _).trans (act_of_byte ab)⟩

theorem b57_step (v : Regs) (m : KernelData) {hd : BitVec 64} {fr na : BitVec 32}
    (h6 : Value.get 64 v[6] = hd) (h9 : Value.get 64 v[9] = hd + 28)
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 na)
    (hr : Readable m (hd + 28) 4) (hl : memLoad m (hd + 28) 32 = fr)
    (hw : Writable image.code m (hd + 28) 4) (hline : InLine (hd + 28) 4) :
    ∃ v', (atBlock 57 Fn.nontrivial_free.b57 v m).blockStep image =
        .next (atBlock 58 Fn.nontrivial_free.b58 v' (memStore m (hd + 28) (fr &&& na))) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[8] = v[8] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[2] = BitVec.setWidth 64 fr := by
  have hn32 : BitVec.setWidth 32 (BitVec.setWidth 64 na) = na := setWidth_32 na
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b57_eval]
  simp only [h6, h9, h7, hr, hl, hw, hline, and_self, ↓reduceIte, beq_self_eq_true, hn32,
    cmpSpec_ZF, Bool.not_true, Bool.false_eq_true]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem b58_step (v : Regs) (m : KernelData) {hd : BitVec 64} {fr ac : BitVec 32}
    (h6 : Value.get 64 v[6] = hd) (h10 : Value.get 64 v[10] = BitVec.setWidth 64 ac)
    (h2 : Value.get 64 v[2] = BitVec.setWidth 64 fr) (hw : Writable image.code m (hd + 24) 4) :
    ∃ v', (atBlock 58 Fn.nontrivial_free.b58 v m).blockStep image =
        .next (atBlock 42 Fn.nontrivial_free.b42 v' (memStore m (hd + 24) (ac &&& fr))) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b58_eval]
  simp only [h6, h10, h2, setWidth_32, hw, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sc_bits32 (w : BitVec 64) :
    BitVec.setWidth 32 (mergeGPR 16 (w.setWidth 16 >>> 6) (BitVec.setWidth 64 (w.setWidth 16))) &&& 63 =
      BitVec.setWidth 32 (BitVec.ofNat 64 (w.toNat / 64 % 64)) := by
  have := congrArg (BitVec.setWidth 32) (AllZero.sc_bits2 w)
  rwa [setWidth_32] at this

theorem b42_step (v : Regs) (m : KernelData) {ga : BitVec 64} {g : Meta}
    (h3 : Value.get 64 v[3] = ga) (hr : Readable m (ga + 32) 2)
    (hl : memLoad m (ga + 32) 16 = g.word.setWidth 16) :
    ∃ v', (atBlock 42 Fn.nontrivial_free.b42 v m).blockStep image =
        .next (if 47 < g.sc then atBlock 45 Fn.nontrivial_free.b45 v' m
          else atBlock 43 Fn.nontrivial_free.b43 v' m) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧ Value.get 64 v'[0] = BitVec.ofNat 64 g.sc := by
  have hsc : g.sc < 64 := Nat.mod_lt _ (by decide)
  have hzx : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc)) = BitVec.ofNat 64 g.sc := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b42_eval]
  simp only [h3, hr, hl, ↓reduceIte, sc_bits32, AllZero.sc_bits2]
  simp only [show g.word.toNat / 64 % 64 = g.sc from rfl, sc_gt47_flag hsc]
  by_cases hc : 47 < g.sc
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (BitVec.setWidth_eq _).trans hzx⟩

theorem b43_step (v : Regs) (m : KernelData) {ga : BitVec 64} {g : Meta}
    (h3 : Value.get 64 v[3] = ga) (h0 : Value.get 64 v[0] = BitVec.ofNat 64 g.sc) (hsc : g.sc < 48)
    (hr : Readable m (ga + 32) 1) (hl : memLoad m (ga + 32) 8 = g.word.setWidth 8) :
    ∃ v', (atBlock 43 Fn.nontrivial_free.b43 v m).blockStep image =
        .next (atBlock 44 Fn.nontrivial_free.b44 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[2] = BitVec.ofNat 64 g.sc ∧ Value.get 64 v'[10] = BitVec.ofNat 64 g.lastIdx := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b43_eval]
  simp only [h3, h0, hr, hl, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (BitVec.setWidth_eq _).trans (sext_sc hsc), (BitVec.setWidth_eq _).trans (lastIdx64 _)⟩

theorem b44_step (v : Regs) (m : KernelData) {sc k : Nat}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc)
    (h10 : Value.get 64 v[10] = BitVec.ofNat 64 k) (hsc : sc < 48) (hk : k < 32)
    (hw : Writable image.code m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 8) :
    ∃ v', (atBlock 44 Fn.nontrivial_free.b44 v m).blockStep image =
        .next (atBlock 45 Fn.nontrivial_free.b45 v' (memStore m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc))
          (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64 - BitVec.ofNat 64 (k + 1)))) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b44_eval]
  simp only [h8, h2, h10, usage_addr sc hsc, cnt_sx k hk, hw, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `free_group` and `free_meta` (blocks 45–51, 59–62, 65, 66) -/

theorem pc147 : place_nontrivial_free.pc Fn.nontrivial_free.code 147 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 6) =
      ctxAddr + BitVec.ofNat 64 0x390 := by
  decide +kernel

theorem pc152 : place_nontrivial_free.pc Fn.nontrivial_free.code 152 + 6 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 7) =
      ctxAddr + BitVec.ofNat 64 0x390 := by
  decide +kernel

theorem pc156 : place_nontrivial_free.pc Fn.nontrivial_free.code 156 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 8) = ctxAddr := by
  decide +kernel

theorem pc165 : place_nontrivial_free.pc Fn.nontrivial_free.code 165 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 9) = ctxAddr + 0x10 := by
  decide +kernel

theorem pc202 : place_nontrivial_free.pc Fn.nontrivial_free.code 202 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 10) =
      ctxAddr + BitVec.ofNat 64 0x350 := by
  decide +kernel

theorem pc225 : place_nontrivial_free.pc Fn.nontrivial_free.code 225 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 13) = ctxAddr + 0x10 := by
  decide +kernel

theorem b45_step (v : Regs) (m : KernelData) {ga wd : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (hr : Readable m (ga + 32) 8) (hl : memLoad m (ga + 32) 64 = wd) :
    ∃ v', (atBlock 45 Fn.nontrivial_free.b45 v m).blockStep image =
        .next (if wd.toNat / 4096 = 0 then atBlock 63 Fn.nontrivial_free.b63 v' m
          else atBlock 46 Fn.nontrivial_free.b46 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b45_eval]
  simp only [h3, hr, hl, ↓reduceIte, maplen_flag]
  by_cases hc : wd.toNat / 4096 = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b46_step (v : Regs) (m : KernelData) {sq : BitVec 8}
    (hr : Readable m (ctxAddr + BitVec.ofNat 64 0x390) 1)
    (hl : memLoad m (ctxAddr + BitVec.ofNat 64 0x390) 8 = sq) :
    ∃ v', (atBlock 46 Fn.nontrivial_free.b46 v m).blockStep image =
        .next (if sq = 255 then atBlock 59 Fn.nontrivial_free.b59 v' m
          else atBlock 47 Fn.nontrivial_free.b47 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b46_eval]
  simp only [pc147, hr, hl, ↓reduceIte, cmpSpec_ZF]
  by_cases hc : sq = 255
  all_goals
    simp only [hc, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr, ne_eq,
      not_false_eq_true, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b47_step (v : Regs) (m : KernelData) {sc : Nat}
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc) (hsc : sc < 64)
    (hw : Writable image.code m (ctxAddr + BitVec.ofNat 64 0x390) 1) :
    ∃ v', (atBlock 47 Fn.nontrivial_free.b47 v m).blockStep image =
        .next (if 7 ≤ sc ∧ sc ≤ 38 then atBlock 48 Fn.nontrivial_free.b48 v'
            (memStore m (ctxAddr + BitVec.ofNat 64 0x390) (BitVec.setWidth 8 (Value.get 64 v[1])))
          else atBlock 49 Fn.nontrivial_free.b49 v'
            (memStore m (ctxAddr + BitVec.ofNat 64 0x390) (BitVec.setWidth 8 (Value.get 64 v[1])))) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] ∧
      Value.get 64 v'[0] = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7) := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b47_eval]
  simp only [h0, pc152, hw, ↓reduceIte, bounce_cond sc hsc]
  by_cases hc : 7 ≤ sc ∧ sc ≤ 38
  all_goals
    first
    | simp only [decide_eq_true hc, ↓reduceIte, if_pos hc, Bool.not_true, Bool.false_eq_true]
    | simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, if_neg hc, Bool.not_false]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem unmap_addr : ∀ sc, sc < 48 → 7 ≤ sc → ctxAddr + cbwSpec 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7))) + 848 =
      ctxAddr + BitVec.ofNat 64 (0x350 + (sc - 7)) := by
  decide

theorem b48_step (v : Regs) (m : KernelData) {sc : Nat}
    (h0 : Value.get 64 v[0] = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7))
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hw : Writable image.code m (ctxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) 1) :
    ∃ v', (atBlock 48 Fn.nontrivial_free.b48 v m).blockStep image =
        .next (atBlock 49 Fn.nontrivial_free.b49 v'
          (memStore m (ctxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) (BitVec.setWidth 8 (Value.get 64 v[1])))) ∧
      NKeep v v' ∧ v'[1] = v[1] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[6] = v[6] ∧ v'[7] = v[7] ∧ v'[8] = v[8] ∧ v'[9] = v[9] ∧ v'[10] = v[10] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b48_eval]
  simp only [h0, pc156, unmap_addr sc hsc h7, hw, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b49_step (v : Regs) (m : KernelData) {ga wd gp : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (hr1 : Readable m (ga + 32) 8) (hl1 : memLoad m (ga + 32) 64 = wd)
    (hr2 : Readable m (ga + 16) 8) (hl2 : memLoad m (ga + 16) 64 = gp) :
    ∃ v', (atBlock 49 Fn.nontrivial_free.b49 v m).blockStep image =
        .next (atBlock 50 Fn.nontrivial_free.b50 v' m) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[0] = gp ∧ Value.get 64 v'[2] = wd &&& 18446744073709547520 := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b49_eval]
  simp only [h3, hr1, hl1, hr2, hl2, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, BitVec.setWidth_eq _, BitVec.setWidth_eq _⟩

theorem b50_step (v : Regs) (m : KernelData) {ga hd : BitVec 64}
    (h3 : Value.get 64 v[3] = ga)
    (hw1 : Writable image.code m (ga + 32) 8)
    (hw2 : Writable image.code (memStore m (ga + 32) (0 : BitVec 64)) ga 16)
    (hw3 : Writable image.code (memStore (memStore m (ga + 32) (0 : BitVec 64)) ga (0 : BitVec 128))
      (ga + 16) 16)
    (hr : Readable (memStore (memStore (memStore m (ga + 32) (0 : BitVec 64)) ga (0 : BitVec 128))
      (ga + 16) (0 : BitVec 128)) (ctxAddr + 0x10) 8)
    (hl : memLoad (memStore (memStore (memStore m (ga + 32) (0 : BitVec 64)) ga (0 : BitVec 128))
      (ga + 16) (0 : BitVec 128)) (ctxAddr + 0x10) 64 = hd) :
    ∃ v', (atBlock 50 Fn.nontrivial_free.b50 v m).blockStep image =
        .next (if hd = 0 then atBlock 66 Fn.nontrivial_free.b66 v'
            (memStore (memStore (memStore m (ga + 32) (0 : BitVec 64)) ga (0 : BitVec 128))
              (ga + 16) (0 : BitVec 128))
          else atBlock 51 Fn.nontrivial_free.b51 v'
            (memStore (memStore (memStore m (ga + 32) (0 : BitVec 64)) ga (0 : BitVec 128))
              (ga + 16) (0 : BitVec 128))) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[1] = hd := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b50_eval]
  simp only [h3, pc165, hw1, hw2, hw3, hr, hl, ↓reduceIte, test_zf]
  by_cases hc : hd = 0
  all_goals
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem b51_step (v : Regs) (m : KernelData) {ga hd tl : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (h1 : Value.get 64 v[1] = hd)
    (hw1 : Writable image.code m (ga + 8) 8)
    (hr1 : Readable (memStore m (ga + 8) hd) hd 8)
    (hl1 : memLoad (memStore m (ga + 8) hd) hd 64 = tl)
    (hw2 : Writable image.code (memStore m (ga + 8) hd) ga 8)
    (hw3 : Writable image.code (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) 8)
    (hr3 : Readable (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) (ga + 8) 8)
    (hl3 : memLoad (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) (ga + 8) 64 = hd)
    (hw4 : Writable image.code (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) hd 8) :
    ∃ v', (atBlock 51 Fn.nontrivial_free.b51 v m).blockStep image =
        .next (atBlock 13 Fn.nontrivial_free.b13 v'
          (memStore (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) hd ga)) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b51_eval]
  simp only [h3, h1, hw1, hr1, hl1, hw2, hw3, hr3, hl3, hw4, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem b66_step' (v : Regs) (m : KernelData) {ga : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (hw1 : Writable image.code m ga 16)
    (hw2 : Writable image.code (memStore m ga (Value.get 128 v[23])) (ctxAddr + 0x10) 8) :
    ∃ v', (atBlock 66 Fn.nontrivial_free.b66 v m).blockStep image =
        .next (atBlock 13 Fn.nontrivial_free.b13 v'
          (memStore (memStore m ga (Value.get 128 v[23])) (ctxAddr + 0x10) ga)) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b66_eval]
  simp only [h3, pc225, hw1, hw2, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem b59_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 59 Fn.nontrivial_free.b59 v m).blockStep image =
        .next (atBlock 61 Fn.nontrivial_free.b61 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[1] = ctxAddr + BitVec.ofNat 64 0x350 + 32 ∧
      Value.get 64 v'[2] = ctxAddr + BitVec.ofNat 64 0x350 := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b59_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
    (BitVec.setWidth_eq _).trans (congrArg (fun x => x + 32) pc202),
    (BitVec.setWidth_eq _).trans pc202⟩

theorem b60_step (v : Regs) (m : KernelData) {p : BitVec 64}
    (h2 : Value.get 64 v[2] = p) (hw1 : Writable image.code m p 1)
    (hw2 : Writable image.code (memStore m p (0 : BitVec 8)) (p + 1) 1) :
    ∃ v', (atBlock 60 Fn.nontrivial_free.b60 v m).blockStep image =
        .next (atBlock 61 Fn.nontrivial_free.b61 v'
          (memStore (memStore m p (0 : BitVec 8)) (p + 1) (0 : BitVec 8))) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[2] = p + 2 := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b60_eval]
  simp only [h2, hw1, hw2, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem b61_step (v : Regs) (m : KernelData) {p q : BitVec 64}
    (h2 : Value.get 64 v[2] = p) (h1 : Value.get 64 v[1] = q) :
    ∃ v', (atBlock 61 Fn.nontrivial_free.b61 v m).blockStep image =
        .next (if p = q then atBlock 62 Fn.nontrivial_free.b62 v' m
          else atBlock 60 Fn.nontrivial_free.b60 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[1] = v[1] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b61_eval]
  simp only [h2, h1, cmpSpec_ZF]
  by_cases hc : p = q
  all_goals
    simp only [hc, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr, ne_eq,
      not_false_eq_true, Bool.false_eq_true, Bool.not_true, Bool.not_false]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b62_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 62 Fn.nontrivial_free.b62 v m).blockStep image =
        .next (atBlock 47 Fn.nontrivial_free.b47 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[1] = 1 := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b62_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

theorem b65_step (v : Regs) (m : KernelData) {sp : BitVec 64}
    (h4 : Value.get 64 v[4] = sp) (hr : Readable m sp 16) (ha : sp.toNat % 16 = 0) :
    ∃ v', (atBlock 65 Fn.nontrivial_free.b65 v m).blockStep image =
        .next (atBlock 50 Fn.nontrivial_free.b50 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧
      Value.get 128 v'[23] = memLoad m sp 128 := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b65_eval]
  simp only [h4, hr, ha, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _⟩

/-! ## The two calls of a nested `free_group` (blocks 63, 64) -/

/-- The return address of the `get_meta` call. -/
noncomputable abbrev ret63 : BitVec 64 := place_nontrivial_free.pc Fn.nontrivial_free.code 216

/-- The return address of the recursive call. -/
noncomputable abbrev ret64 : BitVec 64 := place_nontrivial_free.pc Fn.nontrivial_free.code 222

theorem b63_call (v : Regs) (m : KernelData) {ga sp gp : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (h4 : Value.get 64 v[4] = sp)
    (hr : Readable m (ga + 16) 8) (hl : memLoad m (ga + 16) 64 = gp)
    (hw1 : Writable image.code m sp 16) (ha : sp.toNat % 16 = 0)
    (hw2 : Writable image.code (memStore m sp (Value.get 128 v[23])) (sp - 8) 8) :
    ∃ A : Regs, (atBlock 63 Fn.nontrivial_free.b63 v m).blockStep image =
        .ofOption (Thread.enterFn image "get_meta" A
          (memStore (memStore m sp (Value.get 128 v[23])) (sp - 8) ret63)
          [.call "nontrivial_free" 64 (some ⟨64, ret63⟩)]) ∧
      Value.get 64 A[4] = sp - 8 ∧ Value.get 64 A[7] = gp ∧ Value.get 64 A[9] = gp ∧
      A[3] = v[3] ∧ NKeep v A := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b63_eval]
  simp only [h3, h4, hr, hl, hw1, ha, hw2, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => rfl
  exact ⟨BitVec.setWidth_eq _, BitVec.setWidth_eq _, BitVec.setWidth_eq _, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem b64_call (v : Regs) (m : KernelData) {ga sp gp pa : BitVec 64} {hb : BitVec 8}
    (h3 : Value.get 64 v[3] = ga) (h4 : Value.get 64 v[4] = sp) (h9 : Value.get 64 v[9] = gp)
    (h0 : Value.get 64 v[0] = pa)
    (hr1 : Readable m (gp - 3) 1) (hl1 : memLoad m (gp - 3) 8 = hb)
    (hr2 : Readable m (ga + 16) 8) (hl2 : memLoad m (ga + 16) 64 = gp)
    (hw1 : Writable image.code m gp 8)
    (hw2 : Writable image.code (memStore m gp (0 : BitVec 64)) (sp - 8) 8) :
    ∃ A : Regs, (atBlock 64 Fn.nontrivial_free.b64 v m).blockStep image =
        .ofOption (Thread.enterFn image "nontrivial_free" A
          (memStore (memStore m gp (0 : BitVec 64)) (sp - 8) ret64)
          [.call "nontrivial_free" 65 (some ⟨64, ret64⟩)]) ∧
      Value.get 64 A[4] = sp - 8 ∧ Value.get 64 A[7] = pa ∧
      Value.get 64 A[6] = BitVec.setWidth 64 (BitVec.setWidth 32 hb &&& 31) ∧
      A[3] = v[3] ∧ NKeep v A := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b64_eval]
  simp only [h3, h4, h9, h0, hr1, hl1, hr2, hl2, hw1, hw2, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => rfl
  exact ⟨BitVec.setWidth_eq _, BitVec.setWidth_eq _, BitVec.setWidth_eq _, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Ntf

end ProvableZdr.Mallocng
