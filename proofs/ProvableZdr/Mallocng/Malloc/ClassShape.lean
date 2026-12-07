import ProvableZdr.Mallocng.Malloc.SlotChoice
import ProvableZdr.Mallocng.AllocSlot.GroupSize

namespace ProvableZdr.Mallocng.Malloc
open AllocSlot (groupCount parentClass)
set_option maxRecDepth 20000

/-- The chosen class, including musl's optional promotion to the next odd class. -/
def ChosenClass (n sc : Nat) : Prop :=
  let base := parentClass ((n+3)/16)
  sc = base ∨ (4 ≤ base ∧ base < 32 ∧ base % 2 = 0 ∧ sc = base+1)

private theorem classTable : ∀ u, u < 8191 → parentClass u < 48 ∧ u < sizeClass (parentClass u) := by
  intro u hu
  by_cases small : u < 10
  · simpa only [parentClass,ite_eq_left small] using
      (show ∀ k, k<10 → k<48 ∧ k<sizeClass k by decide) _ small
  let k := (u+1).log2
  let b := 4*k-4
  have kmin : 3≤k := (Nat.le_log2 (by omega : u+1≠0)).2 (by omega)
  have kmax : k<13 := (Nat.log2_lt (by omega : u+1≠0)).2 (by omega)
  have endpoints := (show ∀ q, q<13 → 3≤q →
    4*q-4+3<48 ∧ sizeClass (4*q-4+3) + 1=2^(q+1) by decide) k kmax kmin
  change b+3<48 ∧ sizeClass (b+3)+1=2^(k+1) at endpoints
  obtain ⟨cap,top⟩ := endpoints
  have top' : sizeClass (b+2+1)+1=2^(k+1) := top
  have upper : u+1<2^(k+1) := Nat.lt_log2_self
  rw [parentClass,ite_eq_right small]
  change (let i := if sizeClass (b+1)<u+1 then b+2 else b; (if sizeClass i<u+1 then i+1 else i)<48 ∧
    u<sizeClass (if sizeClass i<u+1 then i+1 else i))
  dsimp only
  by_cases mid : sizeClass (b+1)<u+1
  · rw [ite_eq_left mid]
    split <;> omega
  · rw [ite_eq_right mid]
    split <;> omega

theorem ChosenClass.fits {n sc} (chosen : ChosenClass n sc) (small : n < 131052) :
    sc < 48 ∧ n+4 ≤ 16*sizeClass sc := by
  have result := classTable ((n+3)/16) (by omega)
  rcases chosen with h | ⟨_,lt,_,h⟩
  · rw [h]; exact ⟨result.1,by omega⟩
  · have mono := (show ∀ c, c < 47 → sizeClass c ≤ sizeClass (c+1) by decide) _ (by omega : parentClass ((n+3)/16) < 47)
    rw [h]; exact ⟨by omega,by omega⟩

theorem ChosenClass.atLeastHalfPage {n sc} (chosen : ChosenClass n sc) (high : 24 ≤ sc) : 2029 ≤ n := by
  apply Classical.byContradiction
  intro small
  have low := (show ∀ u, u < 127 → parentClass u < 24 by decide +kernel) ((n+3)/16) (by omega)
  rcases chosen with h | ⟨_,_,even,h⟩ <;> omega

private theorem smallGroupsMultiple {sc usage} (small : sc < 24) : groupCount sc usage ≠ 1 := by
  rw [AllocSlot.groupCount_cap]
  exact (show ∀ c, c<24 → ∀ u, u<129 → groupCount c u ≠ 1 by decide +kernel) _ small _ (by omega)

/-- The two choices made by the group mmap branch. A whole group is rounded up
to pages, or a single allocation gets a mapping sized to its own request. -/
def MappedSizing (g : Meta) (sc count n : Nat) : Prop :=
  (g.lastIdx + 1 = count ∧ g.maplen = (16 * (sizeClass sc * count) + 16 + 4095) / 4096) ∨
  (g.lastIdx = 0 ∧ g.maplen = (n + 20 + 4095) / 4096 ∧
    (4096 * g.maplen < 16 * sizeClass sc + 16 ∨ 4 ≤ g.maplen))

/-- Both mmap size choices establish the immutable group bounds. Their actual
stride also accommodates the request that caused the new mapping. -/
theorem freshMapped_bounds {g : Meta} {sc usage count n : Nat}
    (chosen : ChosenClass n sc) (small : n < 131052) (cls : g.sc = sc)
    (counts : count = groupCount sc usage ∨ count = 2 ∨ count = 3 ∨ count = 5)
    (mapping : MappedSizing g sc count n) : g.ClassedBounds ∧ n + 4 ≤ g.stride := by
  obtain ⟨hsc, fit⟩ := chosen.fits small
  obtain ⟨pos, cap, rpos, rcap⟩ := AllocSlot.groupMmap_pageBounds sc usage count n hsc counts small
  rcases mapping with ⟨slots, pages⟩ | ⟨one, pages, individual⟩
  · have units : sizeClass sc * count < 65536 := by
      rcases counts with h | rfl | rfl | rfl
      · rw [h]; exact (AllocSlot.groupCount_facts sc usage hsc).2.2.1
      all_goals have := GetMeta.sizeClass_le sc; omega
    refine ⟨⟨by rw [cls, slots]; omega, ?_⟩, ?_⟩
    · intro one _
      have c1 : count = 1 := by omega
      have hi : 24 ≤ sc := by
        apply Classical.byContradiction
        intro h
        have many := smallGroupsMultiple (usage := usage) (by omega : sc < 24)
        rcases counts with h | h | h | h <;> omega
      refine ⟨cls ▸ hi, by omega, ?_⟩
      intro lt
      have sz := (show ∀ c, c < 28 → sizeClass c ≤ 255 by decide) sc (cls ▸ lt)
      rw [pages, c1, Nat.mul_one]; omega
    · rw [Meta.stride]
      split
      · next h =>
        have c1 : count = 1 := by omega
        rw [pages, c1, Nat.mul_one]; omega
      · rwa [cls]
  · have hi : 24 ≤ sc := by
      apply Classical.byContradiction
      intro h
      have sz := (show ∀ c, c < 24 → sizeClass c ≤ 127 by decide) sc (by omega)
      rcases individual with h | h <;> omega
    refine ⟨⟨?_, fun _ _ => ⟨cls ▸ hi, by omega, ?_⟩⟩, ?_⟩
    · rw [one, Nat.zero_add, Nat.mul_one, cls]
      exact Nat.le_trans (GetMeta.sizeClass_le sc) (by decide)
    · intro lt
      have sz := (show ∀ c, c < 28 → sizeClass c ≤ 255 by decide) sc (cls ▸ lt)
      omega
    · rw [Meta.stride, ite_eq_left ⟨one, by omega⟩]; omega

/-- A later request in the chosen class can use the immutable creation bounds
to establish every layout obligation of the malloc header stores. -/
theorem layout_of_bounds {g : Meta} {n : Nat} (bounds : g.ClassedBounds)
    (chosen : ChosenClass n g.sc) (small : n < 131052) : UserLayout g n := by
  have range := (chosen.fits small).1
  by_cases single : g.lastIdx = 0 ∧ g.maplen ≠ 0
  · obtain ⟨hi, cap, page⟩ := bounds.singleton single.1 single.2
    apply UserLayout.singleton single.1 (Nat.pos_of_ne_zero single.2) cap
    by_cases large : 28 ≤ g.sc
    · exact .inl ((show ∀ c, c < 48 → 28 ≤ c → 256 ≤ sizeClass c by decide) _ range large)
    · exact .inr ⟨page (by omega),
        (show ∀ c, c < 48 → 24 ≤ c → 128 ≤ sizeClass c by decide) _ range hi,
        chosen.atLeastHalfPage hi⟩
  · exact .regular range (by rw [Meta.stride, ite_eq_right single]) bounds.units

/-- On reuse the masks and static group bounds independently give capacity
and a representable user header for the newly chosen request. -/
theorem reused_layout {E H g n} (wf : HeapWF E H) (member : g ∈ H.metas)
    (chosen : ChosenClass n g.sc) (small : n < 131052) (vacant : g.avail ≠ 0 ∨ g.freed ≠ 0) :
    UserLayout g n ∧ n + 4 ≤ g.stride := by
  obtain ⟨range, within⟩ := chosen.fits small
  exact ⟨layout_of_bounds (wf.classBounds g member range) chosen small,
    Nat.le_trans within ((wf.reuseSafe g member).fits vacant)⟩

theorem freshMapped_layout {g : Meta} {sc usage count n : Nat}
    (chosen : ChosenClass n sc) (small : n < 131052) (cls : g.sc=sc)
    (counts : count=groupCount sc usage ∨ count=2 ∨ count=3 ∨ count=5)
    (mapping : MappedSizing g sc count n) : UserLayout g n ∧ n+4 ≤ g.stride := by
  obtain ⟨bounds, fits⟩ := freshMapped_bounds chosen small cls counts mapping
  exact ⟨layout_of_bounds bounds (cls ▸ chosen) small, fits⟩

end ProvableZdr.Mallocng.Malloc
