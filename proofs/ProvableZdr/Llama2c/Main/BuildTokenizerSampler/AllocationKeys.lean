import ProvableZdr.Mallocng.Calloc.LiveBytes

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open LinuxUser LinuxUserProofs Mallocng

/-- A live user pointer identifies its allocator slot even for a zero-size allocation. -/
theorem pointerKeys {E m J} (inv : HeapInv E m J) :
    J.allocs.Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold HeapState.allocs
  apply List.pairwise_filterMap.mpr
  have keys : J.slots.Pairwise (fun a b => (a.owner,a.idx) ≠ (b.owner,b.idx)) :=
    List.pairwise_map.mp inv.1.slotKeys
  apply keys.imp_of_mem
  intro a b ha hb different x hx y hy
  cases oa : a.occ with
  | group _ => simp [oa] at hx
  | user n =>
    cases ob : b.occ with
    | group _ => simp [ob] at hy
    | user k =>
      simp [oa] at hx
      simp [ob] at hy
      subst x; subst y
      exact fun eqn => different (Calloc.same_key_of_ptr inv ha hb eqn)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
