import ProvableZdr.Gate.Census.Step
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Census.Rows.F400000
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400047
import ProvableZdr.Gate.Census.Rows.F400083
import ProvableZdr.Gate.Census.Rows.F4000c0
import ProvableZdr.Gate.Census.Rows.F4000e0
import ProvableZdr.Gate.Census.Rows.F400100
import ProvableZdr.Gate.Census.Rows.F400120
import ProvableZdr.Gate.Census.Rows.F400140
import ProvableZdr.Gate.Census.Rows.F400160
import ProvableZdr.Gate.Census.Rows.F400180
import ProvableZdr.Gate.Census.Rows.F4001a0
import ProvableZdr.Gate.Census.Rows.F4001c0
import ProvableZdr.Gate.Census.Rows.F4001e0
import ProvableZdr.Gate.Census.Rows.F400200
import ProvableZdr.Gate.Census.Rows.F400220
import ProvableZdr.Gate.Census.Rows.F400240
import ProvableZdr.Gate.Census.Rows.F400260
import ProvableZdr.Gate.Census.Rows.F400280
import ProvableZdr.Gate.Census.Rows.F4002a0
import ProvableZdr.Gate.Census.Rows.F4002c0
import ProvableZdr.Gate.Census.Rows.F4002e0
import ProvableZdr.Gate.Census.Rows.F400310
import ProvableZdr.Gate.Census.Rows.F400330
import ProvableZdr.Gate.Census.Rows.F400350
import ProvableZdr.Gate.Census.Rows.F400370
import ProvableZdr.Gate.Census.Rows.F400390
import ProvableZdr.Gate.Census.Rows.F4003b0
import ProvableZdr.Gate.Census.Rows.F4003d0
import ProvableZdr.Gate.Census.Rows.F4003f0
import ProvableZdr.Gate.Census.Rows.F400400
import ProvableZdr.Gate.Census.Rows.F400510
import ProvableZdr.Gate.Census.Rows.F400560
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P01
import ProvableZdr.Gate.Census.Rows.F4011a0P02
import ProvableZdr.Gate.Census.Rows.F4011a0P03
import ProvableZdr.Gate.Census.Rows.F4011a0P04
import ProvableZdr.Gate.Census.Rows.F4011a0P05
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4011a0P08
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P11
import ProvableZdr.Gate.Census.Rows.F4011a0P12
import ProvableZdr.Gate.Census.Rows.F4011a0P13
import ProvableZdr.Gate.Census.Rows.F4011a0P14
import ProvableZdr.Gate.Census.Rows.F4011a0P15
import ProvableZdr.Gate.Census.Rows.F4011a0P16
import ProvableZdr.Gate.Census.Rows.F4011a0P17
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F4011a0P19
import ProvableZdr.Gate.Census.Rows.F4011a0P20
import ProvableZdr.Gate.Census.Rows.F405e1f
import ProvableZdr.Gate.Census.Rows.F405e30
import ProvableZdr.Gate.Census.Rows.F405e40
import ProvableZdr.Gate.Census.Rows.F405e49
import ProvableZdr.Gate.Census.Rows.F405e60
import ProvableZdr.Gate.Census.Rows.F405e70
import ProvableZdr.Gate.Census.Rows.F406010
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406410
import ProvableZdr.Gate.Census.Rows.F406520
import ProvableZdr.Gate.Census.Rows.F406578
import ProvableZdr.Gate.Census.Rows.F406580
import ProvableZdr.Gate.Census.Rows.F4065d0
import ProvableZdr.Gate.Census.Rows.F4066d0
import ProvableZdr.Gate.Census.Rows.F406720
import ProvableZdr.Gate.Census.Rows.F4067f0
import ProvableZdr.Gate.Census.Rows.F406820

/-! # Complete 4,841-PC step specification table for PID-1 gate text

Combines `SpecialRows` (18 PCs: 11 REP, 2 `call *%r12`, 5 switches) with all 78 generated
row modules (4,823 PCs), builds an O(1) lookup table `kindTable : Array (Option StepKind)`,
and verifies by `decide +kernel` that every PC in `ReleasePC.reached` is covered with a
kernel-checked `StepSpec`. -/

namespace ProvableZdr.Gate.Proof.Census.All
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census

def allRegions : List (List (BitVec 64 × StepKind)) :=
  [ SpecialRows.entries,
    F400000.entries,
    F400014.entries,
    F400047.entries,
    F400083.entries,
    F4000c0.entries,
    F4000e0.entries,
    F400100.entries,
    F400120.entries,
    F400140.entries,
    F400160.entries,
    F400180.entries,
    F4001a0.entries,
    F4001c0.entries,
    F4001e0.entries,
    F400200.entries,
    F400220.entries,
    F400240.entries,
    F400260.entries,
    F400280.entries,
    F4002a0.entries,
    F4002c0.entries,
    F4002e0.entries,
    F400310.entries,
    F400330.entries,
    F400350.entries,
    F400370.entries,
    F400390.entries,
    F4003b0.entries,
    F4003d0.entries,
    F4003f0.entries,
    F400400.entries,
    F400510.entries,
    F400560.entries,
    F4005f0.entries,
    F400980P0.entries,
    F400980P1.entries,
    F400980P2.entries,
    F4011a0P00.entries,
    F4011a0P01.entries,
    F4011a0P02.entries,
    F4011a0P03.entries,
    F4011a0P04.entries,
    F4011a0P05.entries,
    F4011a0P06.entries,
    F4011a0P07.entries,
    F4011a0P08.entries,
    F4011a0P09.entries,
    F4011a0P10.entries,
    F4011a0P11.entries,
    F4011a0P12.entries,
    F4011a0P13.entries,
    F4011a0P14.entries,
    F4011a0P15.entries,
    F4011a0P16.entries,
    F4011a0P17.entries,
    F4011a0P18.entries,
    F4011a0P19.entries,
    F4011a0P20.entries,
    F405e1f.entries,
    F405e30.entries,
    F405e40.entries,
    F405e49.entries,
    F405e60.entries,
    F405e70.entries,
    F406010.entries,
    F406060.entries,
    F4062b0.entries,
    F406310.entries,
    F4063b0.entries,
    F406410.entries,
    F406520.entries,
    F406578.entries,
    F406580.entries,
    F4065d0.entries,
    F4066d0.entries,
    F406720.entries,
    F4067f0.entries,
    F406820.entries
  ]

def allEntries : List (BitVec 64 × StepKind) := allRegions.flatten

theorem allEntries_spec : StepRegion allEntries := by
  intro p hp
  obtain ⟨reg, hreg, hmem⟩ := List.mem_flatten.mp hp
  simp only [allRegions, List.mem_cons, List.not_mem_nil, or_false] at hreg
  rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SpecialRows.step_region p hmem
  · exact F400000.step_region p hmem
  · exact F400014.step_region p hmem
  · exact F400047.step_region p hmem
  · exact F400083.step_region p hmem
  · exact F4000c0.step_region p hmem
  · exact F4000e0.step_region p hmem
  · exact F400100.step_region p hmem
  · exact F400120.step_region p hmem
  · exact F400140.step_region p hmem
  · exact F400160.step_region p hmem
  · exact F400180.step_region p hmem
  · exact F4001a0.step_region p hmem
  · exact F4001c0.step_region p hmem
  · exact F4001e0.step_region p hmem
  · exact F400200.step_region p hmem
  · exact F400220.step_region p hmem
  · exact F400240.step_region p hmem
  · exact F400260.step_region p hmem
  · exact F400280.step_region p hmem
  · exact F4002a0.step_region p hmem
  · exact F4002c0.step_region p hmem
  · exact F4002e0.step_region p hmem
  · exact F400310.step_region p hmem
  · exact F400330.step_region p hmem
  · exact F400350.step_region p hmem
  · exact F400370.step_region p hmem
  · exact F400390.step_region p hmem
  · exact F4003b0.step_region p hmem
  · exact F4003d0.step_region p hmem
  · exact F4003f0.step_region p hmem
  · exact F400400.step_region p hmem
  · exact F400510.step_region p hmem
  · exact F400560.step_region p hmem
  · exact F4005f0.step_region p hmem
  · exact F400980P0.step_region p hmem
  · exact F400980P1.step_region p hmem
  · exact F400980P2.step_region p hmem
  · exact F4011a0P00.step_region p hmem
  · exact F4011a0P01.step_region p hmem
  · exact F4011a0P02.step_region p hmem
  · exact F4011a0P03.step_region p hmem
  · exact F4011a0P04.step_region p hmem
  · exact F4011a0P05.step_region p hmem
  · exact F4011a0P06.step_region p hmem
  · exact F4011a0P07.step_region p hmem
  · exact F4011a0P08.step_region p hmem
  · exact F4011a0P09.step_region p hmem
  · exact F4011a0P10.step_region p hmem
  · exact F4011a0P11.step_region p hmem
  · exact F4011a0P12.step_region p hmem
  · exact F4011a0P13.step_region p hmem
  · exact F4011a0P14.step_region p hmem
  · exact F4011a0P15.step_region p hmem
  · exact F4011a0P16.step_region p hmem
  · exact F4011a0P17.step_region p hmem
  · exact F4011a0P18.step_region p hmem
  · exact F4011a0P19.step_region p hmem
  · exact F4011a0P20.step_region p hmem
  · exact F405e1f.step_region p hmem
  · exact F405e30.step_region p hmem
  · exact F405e40.step_region p hmem
  · exact F405e49.step_region p hmem
  · exact F405e60.step_region p hmem
  · exact F405e70.step_region p hmem
  · exact F406010.step_region p hmem
  · exact F406060.step_region p hmem
  · exact F4062b0.step_region p hmem
  · exact F406310.step_region p hmem
  · exact F4063b0.step_region p hmem
  · exact F406410.step_region p hmem
  · exact F406520.step_region p hmem
  · exact F406578.step_region p hmem
  · exact F406580.step_region p hmem
  · exact F4065d0.step_region p hmem
  · exact F4066d0.step_region p hmem
  · exact F406720.step_region p hmem
  · exact F4067f0.step_region p hmem
  · exact F406820.step_region p hmem

/-! ### Fast O(N log W) kernel bitset tree proving all 4,841 reached PCs are covered -/

private inductive BitTree
  | leaf (mask : Nat)
  | node (l r : BitTree)

private def BitTree.empty : Nat → BitTree
  | 0 => .leaf 0
  | d + 1 => let t := BitTree.empty d; .node t t

private def BitTree.get (w : Nat) : Nat → BitTree → Nat
  | _, .leaf m => m
  | 0, .node l _ => l.get w 0
  | d + 1, .node l r =>
    if w < 2 ^ d then l.get w d else r.get (w - 2 ^ d) d

private def BitTree.setBit (w bit : Nat) : Nat → BitTree → BitTree
  | _, .leaf m => .leaf (m ||| (1 <<< bit))
  | 0, t => t
  | d + 1, .node l r =>
    if w < 2 ^ d then .node (l.setBit w bit d) r
    else .node l (r.setBit (w - 2 ^ d) bit d)

private def BitTree.depthOk : Nat → BitTree → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | d + 1, .leaf _ => False
  | d + 1, .node l r => l.depthOk d ∧ r.depthOk d

private theorem BitTree.depthOk_empty (d : Nat) : (BitTree.empty d).depthOk d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private theorem BitTree.depthOk_setBit {d w bit : Nat} {t : BitTree} (h : t.depthOk d) :
    (t.setBit w bit d).depthOk d := by
  induction d generalizing w t with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => cases h
  | succ d ih =>
    cases t with
    | leaf _ => cases h
    | node l r =>
      simp only [BitTree.setBit]
      split
      · exact ⟨ih h.1, h.2⟩
      · exact ⟨h.1, ih h.2⟩

private theorem BitTree.get_empty (d w : Nat) : (BitTree.empty d).get w d = 0 := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => simp only [BitTree.empty, BitTree.get]; split <;> exact ih _

private theorem BitTree.get_setBit {d w0 bit w : Nat} {t : BitTree}
    (hok : t.depthOk d) (hw0 : w0 < 2 ^ d) (hw : w < 2 ^ d) :
    (t.setBit w0 bit d).get w d =
      if w = w0 then t.get w d ||| (1 <<< bit) else t.get w d := by
  induction d generalizing w0 w t with
  | zero =>
    cases t with
    | leaf m =>
      have : w = w0 := by omega
      simp [BitTree.setBit, BitTree.get, this]
    | node _ _ => cases hok
  | succ d ih =>
    cases t with
    | leaf _ => cases hok
    | node l r =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      simp only [BitTree.setBit]
      split
      · rename_i h0
        simp only [BitTree.get]
        split
        · rename_i hw1
          exact ih hok.1 h0 hw1
        · rename_i hw1
          have hne : w ≠ w0 := by omega
          simp [hne]
      · rename_i h0
        simp only [BitTree.get]
        split
        · rename_i hw1
          have hne : w ≠ w0 := by omega
          simp [hne]
        · rename_i hw1
          have heq := ih hok.2 (by omega : w0 - 2 ^ d < 2 ^ d) (by omega : w - 2 ^ d < 2 ^ d)
          have hiff : (w - 2 ^ d = w0 - 2 ^ d) ↔ (w = w0) := by omega
          simpa [hiff] using heq

private def insertMask : List (BitVec 64 × StepKind) → BitTree → BitTree
  | [], t => t
  | (pc, _) :: rest, t =>
    if 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 then
      let off := pc.toNat - 0x400000
      insertMask rest (t.setBit (off / 64) (off % 64) 9)
    else
      insertMask rest t

private def coveredTree : BitTree :=
  insertMask allEntries (BitTree.empty 9)

private theorem testBit_one_shiftLeft {b0 b : Nat} (h : (1 <<< b0).testBit b = true) : b = b0 := by
  rw [Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.2
  cases hdiff : b - b0 with
  | zero => omega
  | succ k =>
    rw [hdiff] at h1
    simp [Nat.testBit_succ] at h1

private theorem insertMask_sound (xs : List (BitVec 64 × StepKind)) (t : BitTree)
    (hok : t.depthOk 9)
    (ht : ∀ off < 0x7000, (t.get (off / 64) 9).testBit (off % 64) = true →
      ∃ p ∈ allEntries, p.1.toNat = 0x400000 + off)
    (hxs : ∀ p ∈ xs, p ∈ allEntries) :
    ∀ off < 0x7000, ((insertMask xs t).get (off / 64) 9).testBit (off % 64) = true →
      ∃ p ∈ allEntries, p.1.toNat = 0x400000 + off := by
  induction xs generalizing t with
  | nil => exact ht
  | cons head tail ih =>
    rcases head with ⟨pc, k0⟩
    unfold insertMask
    have htail : ∀ p ∈ tail, p ∈ allEntries := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
    split
    · rename_i hrange
      apply ih _ (BitTree.depthOk_setBit hok) _ htail
      intro off hoff hbit
      have hget := BitTree.get_setBit hok
        (by omega : (pc.toNat - 0x400000) / 64 < 2 ^ 9)
        (by omega : off / 64 < 2 ^ 9)
        (bit := (pc.toNat - 0x400000) % 64)
      rw [hget] at hbit
      split at hbit
      · rename_i hw
        rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hold | hnew
        · exact ht off hoff hold
        · have hb := testBit_one_shiftLeft hnew
          exact ⟨(pc, k0), hxs _ (List.mem_cons_self ..), by show pc.toNat = 0x400000 + off; omega⟩
      · exact ht off hoff hbit
    · exact ih t hok ht htail

private theorem coveredTree_sound {off : Nat} (hoff : off < 0x7000)
    (hbit : (coveredTree.get (off / 64) 9).testBit (off % 64) = true) :
    ∃ p ∈ allEntries, p.1.toNat = 0x400000 + off := by
  apply insertMask_sound allEntries (BitTree.empty 9) (BitTree.depthOk_empty 9) _ (fun _ hp => hp) off hoff hbit
  intro o _ h0
  rw [BitTree.get_empty] at h0
  simp at h0

private def checkWords : Nat → Bool
  | 0 => true
  | w + 1 =>
    let req := (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords)[w]?.getD 0
    let cov := coveredTree.get w 9
    ((req &&& cov) == req) && checkWords w

private theorem checkWords_sound {n : Nat} (h : checkWords n = true) :
    ∀ w < n,
      let req := (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords)[w]?.getD 0
      req &&& coveredTree.get w 9 = req := by
  induction n with
  | zero => intro w hw; omega
  | succ m ih =>
    simp only [checkWords, Bool.and_eq_true, beq_iff_eq] at h
    intro w hw
    by_cases heq : w = m
    · subst heq; exact h.1
    · exact ih h.2 w (by omega)

set_option maxRecDepth 8192 in
private theorem coveredTree_complete : checkWords 448 = true := by decide +kernel

private theorem reached_bounds {pc : Nat} (h : ReleasePC.reached pc = true) :
    0x400000 ≤ pc ∧ pc < 0x407000 := by
  unfold ReleasePC.reached ReleasePC.entry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, Classical.byContradiction fun hge => ?_⟩
  have hsz : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords).size ≤ 448 := by
    decide +kernel
  have hout : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords).size ≤
      (pc - 0x400000) / 64 := by omega
  have hnone : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords)[(pc - 0x400000) / 64]? = none :=
    Array.getElem?_eq_none hout
  have hbit := h.2
  rw [hnone] at hbit
  simp at hbit

/-- Every reached gate PC appears in `allEntries` with a kernel-checked `StepSpec`. -/
theorem stepSpec_of_reached {pc : BitVec 64} (h : ReleasePC.reached pc.toNat = true) :
    ∃ k, (pc, k) ∈ allEntries ∧ StepSpec pc k := by
  obtain ⟨hlo, hhi⟩ := reached_bounds h
  have hreq : ((privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords)[(pc.toNat - 0x400000) / 64]?.getD 0).testBit
      ((pc.toNat - 0x400000) % 64) = true := by
    unfold ReleasePC.reached ReleasePC.entry at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  have hsub := checkWords_sound coveredTree_complete ((pc.toNat - 0x400000) / 64) (by omega)
  have hcov : (coveredTree.get ((pc.toNat - 0x400000) / 64) 9).testBit ((pc.toNat - 0x400000) % 64) = true := by
    have ht := congrArg (fun n => n.testBit ((pc.toNat - 0x400000) % 64)) hsub
    rw [Nat.testBit_and, hreq, Bool.true_and] at ht
    exact ht
  obtain ⟨p, hmem, hpc⟩ := coveredTree_sound (by omega : pc.toNat - 0x400000 < 0x7000) hcov
  have hp1 : p.1 = pc := BitVec.toNat_inj.mp (by omega)
  have hpair : (pc, p.2) ∈ allEntries := by
    have : p = (pc, p.2) := Prod.ext hp1 rfl
    exact this ▸ hmem
  exact ⟨p.2, hpair, allEntries_spec (pc, p.2) hpair⟩

end ProvableZdr.Gate.Proof.Census.All
