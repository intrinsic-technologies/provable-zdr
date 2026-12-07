import ProvableZdr.Mallocng.Inv

/-! The count chosen by `alloc_group` before it decides whether to nest. On the nested path
`size_to_class` chooses the enclosing class. The rank below bounds the simultaneous
`alloc_slot` frames, including the innermost frame which can allocate a mapping. -/

namespace ProvableZdr.Mallocng.AllocSlot

/-- Halve a count while the test succeeds. The tables supply positive counts. -/
def halveWhile (test : Nat → Bool) (count : Nat) : Nat :=
  if 1 < count ∧ test count then halveWhile test (count / 2) else count
termination_by count

/-- The slot count just before the half-page test in `alloc_group`. The medium-class
loops reduce the initial count for sparse usage and then for the 16-bit slot offset. -/
def groupCount (sc usage : Nat) : Nat :=
  let units := sizeClass sc
  if sc < 9 then
    let row := 3 * sc
    let col := if 4 * smallCnt.getD row 0 ≤ usage then 0
      else if 4 * smallCnt.getD (row + 1) 0 ≤ usage then 1 else 2
    smallCnt.getD (row + col) 0
  else
    let start := medCnt.getD (sc % 4) 0
    let reduced := halveWhile (fun c => c % 2 == 0 && decide (usage < 4 * c)) start
    let count := halveWhile (fun c => decide (65536 ≤ units * c)) reduced
    if count = 1 ∧ 16 * units + 16 ≤ 2048 then 2 else count

/-- The comparisons on usage only inspect thresholds at most 128. -/
theorem groupCount_cap (sc usage : Nat) :
    groupCount sc usage = groupCount sc (min usage 128) := by
  by_cases hu : usage ≤ 128
  · rw [Nat.min_eq_left hu]
  rw [Nat.min_eq_right (by omega)]
  by_cases hs : sc < 9
  · have bounds : ∀ i, i < 9 → 4 * smallCnt.getD (3 * i) 0 ≤ 128 := by decide
    have h := bounds sc hs
    simp only [groupCount, ite_eq_left hs, ite_eq_left h,
      ite_eq_left (show 4 * smallCnt.getD (3 * sc) 0 ≤ usage by omega)]
  · have bounds : ∀ i, i < 4 → 4 * medCnt.getD i 0 ≤ 128 := by decide
    have h := bounds (sc % 4) (Nat.mod_lt _ (by decide))
    have skip (u : Nat) (hu : 128 ≤ u) :
        halveWhile (fun c => c % 2 == 0 && decide (u < 4 * c)) (medCnt.getD (sc % 4) 0) =
          medCnt.getD (sc % 4) 0 := by
      rw [halveWhile]
      simp only [decide_eq_false (show ¬ u < 4 * medCnt.getD (sc % 4) 0 by omega),
        Bool.and_false, Bool.false_eq_true, and_false, ite_false]
    simp only [groupCount, hs, ↓reduceIte, skip usage (by omega), skip 128 (by decide)]

/-- The class selected at the recursive call. Its request is `16 * units + 12`, so
`(request + 3) >> 4 = units`. For larger requests `31 - clz` is the binary logarithm. -/
def parentClass (units : Nat) : Nat :=
  if units < 10 then units else
    let n := units + 1
    let base := 4 * n.log2 - 4
    let i := if sizeClass (base + 1) < n then base + 2 else base
    if sizeClass i < n then i + 1 else i

/-- Remaining `alloc_slot` frames. Only classes 15, 19 and 23 can be recursive callees. -/
def frameBound (sc : Nat) : Nat :=
  if sc < 15 then 4 else if sc < 19 then 3 else if sc < 23 then 2 else 1

/-- A nested group fits in its enclosing slot, whose class increases and whose
remaining frame budget strictly decreases. The count also fits the masks and offsets. -/
theorem groupCount_facts (sc usage : Nat) (hsc : sc < 48) :
    let count := groupCount sc usage
    let units := sizeClass sc * count
    0 < count ∧ count ≤ 32 ∧ units < 65536 ∧
      (16 * units + 16 ≤ 2048 →
        let parent := parentClass units
        (parent = 15 ∨ parent = 19 ∨ parent = 23) ∧ sc < parent ∧
          units + 1 ≤ sizeClass parent ∧ frameBound parent < frameBound sc) := by
  rw [groupCount_cap sc usage]
  have hu : min usage 128 < 129 := by omega
  generalize min usage 128 = u at hu ⊢
  clear usage
  revert sc u
  set_option maxRecDepth 8192 in decide +kernel

/-- At zero usage class 0 nests into 15, then 19, then 23, which requests a mapping. -/
theorem zeroUsage_chain :
    parentClass (sizeClass 0 * groupCount 0 0) = 15 ∧
    parentClass (sizeClass 15 * groupCount 15 0) = 19 ∧
    parentClass (sizeClass 19 * groupCount 19 0) = 23 ∧
    (sizeClass 0 * groupCount 0 0 + 1) * 16 ≤ 2048 ∧
    (sizeClass 15 * groupCount 15 0 + 1) * 16 ≤ 2048 ∧
    (sizeClass 19 * groupCount 19 0 + 1) * 16 ≤ 2048 ∧
    2048 < (sizeClass 23 * groupCount 23 0 + 1) * 16 := by decide +kernel

/-- The two lengths which the group path may round up to whole pages. Its bounce and
usage adjustments can replace the initial count with 2, 3 or 5. An individually mapped
slot uses the request plus its header and trailer instead. -/
theorem groupMmap_pageBounds (sc usage count request : Nat) (hsc : sc < 48)
    (hcount : count = groupCount sc usage ∨ count = 2 ∨ count = 3 ∨ count = 5)
    (hreq : request < 131052) :
    0 < (16 * (sizeClass sc * count) + 16 + 4095) / 4096 ∧
    (16 * (sizeClass sc * count) + 16 + 4095) / 4096 ≤ 256 ∧
    0 < (request + 20 + 4095) / 4096 ∧ (request + 20 + 4095) / 4096 ≤ 32 := by
  have fits : sizeClass sc * count < 65536 := by
    obtain original | rfl | rfl | rfl := hcount
    · rw [original]
      exact (groupCount_facts sc usage hsc).2.2.1
    all_goals
      have bounded : ∀ i, i < 48 → sizeClass i ≤ 8191 := by decide
      have := bounded sc hsc
      omega
  omega

end ProvableZdr.Mallocng.AllocSlot
