import ProvableZdr.Mallocng.AllocMeta.Protected

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

/-- Mapped addresses outside the entry heap stay outside its later regions.
This includes caller stack and retained pages during internal metadata calls. -/
def AmPlacement (H : HeapState) (m : KernelData) (regs : List Region) : Prop :=
  ∀ x, (Memory.space m).mappingAt? x ≠ none →
    (∀ r ∈ H.regions, ¬ (r.base.toNat ≤ x ∧ x < r.base.toNat + r.len)) →
    ∀ r ∈ regs, ¬ (r.base.toNat ≤ x ∧ x < r.base.toNat + r.len)

namespace AmPlacement

variable {H J : HeapState} {m z : KernelData} {regs regs' : List Region}

theorem refl (H : HeapState) (m : KernelData) : AmPlacement H m H.regions := fun _ _ outside => outside

theorem sub (h : AmPlacement H m regs) (inside : ∀ r ∈ regs', ∃ t ∈ regs, Within r.range t.range) :
    AmPlacement H m regs' := by
  intro x mapped off r hr point
  obtain ⟨t,ht,left,right⟩ := inside _ hr
  simp only [Region.range] at left right
  exact h _ mapped off t ht ⟨Nat.le_trans left point.1,Nat.lt_of_lt_of_le point.2 right⟩

/-- Both range endpoints may be on either side. The retained range and the
region have positive length, so any overlap has an actual common byte. -/
theorem apart {w : Range} (h : AmPlacement H m regs) (rd : Readable m w.1 w.2) (nonempty : 0<w.2)
    (apart : ∀ r ∈ H.regions,NumDisjoint w r.range) {r : Region} (member : r ∈ regs) (pos : 0<r.len) :
    NumDisjoint w r.range := by
  apply Classical.byContradiction
  intro overlapping
  unfold NumDisjoint Region.range at overlapping
  simp only [not_or] at overlapping
  let x := max w.1.toNat r.base.toNat
  have wl : w.1.toNat ≤ x := Nat.le_max_left _ _
  have rl : r.base.toNat ≤ x := Nat.le_max_right _ _
  have wh : x < w.1.toNat + w.2 := by change _ ∧ _ at overlapping; unfold x; omega
  have rh : x < r.base.toNat + r.len := by change _ ∧ _ at overlapping; unfold x; omega
  obtain ⟨mp,mapped,_⟩ := rd.2 (x-w.1.toNat) (by omega)
  rw [show w.1.toNat + (x-w.1.toNat) = x by omega] at mapped
  apply h x (fun none => by rw [none] at mapped; cases mapped) (fun t ht point => ?_) r member ⟨rl,rh⟩
  have d := apart t ht
  simp only [NumDisjoint,Region.range] at d
  omega

end AmPlacement

end ProvableZdr.Mallocng
