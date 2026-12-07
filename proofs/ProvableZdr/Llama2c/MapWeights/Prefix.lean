import ProvableZdr.Llama2c.Launch.WeightPrefix
import ProvableZdr.Llama2c.MapWeights.Contract

namespace ProvableZdr.Llama2c.MapWeights

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng
open Llama2c.Main.Cleanup Composition Composition.Concrete

/-- The teardown index reads the pointer installed by the corresponding mapper
    allocation. The weights argument points 32 bytes into the transformer. -/
private theorem objectCell {m base map} {ptr : Allocation → BitVec 64}
    (o : Object m (base + 80 + 32) map (ptr .embedding) (fun f => ptr (.descriptor f)))
    (i : Nat) (hi : i < Allocation.all.length) :
    transformerField m (base + 80) i = ptr Allocation.all[i] := by
  change i < 10 at hi
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .tokens
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.tokens
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .query
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .key
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .value
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .attentionOut
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .gate
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .down
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .up
  · simpa [transformerField, Allocation.all, member, BitVec.add_assoc] using o.table .classifier

/-- Package the ten grants of a successful native return with the mapper's
    physical caller frame. The heap invariant supplies pointer separation. -/
theorem weightPrefixOfObject {l : Launch} {H : HeapState} {s : KernelState} {base map}
    (ptr : Allocation → BitVec 64) (old : List Llama2c.Range)
    (o : Object s.external (base + 80 + 32) map (ptr .embedding) (fun f => ptr (.descriptor f)))
    (inv : HeapInv (heapEnv l) s.external H)
    (recorded : H.allocs = Allocation.all.foldl (fun xs a => (ptr a, a.bytes) :: xs) old)
    (nonzero : ∀ a, ptr a ≠ 0)
    (fd : memLoad s.external (base+80+264) 32 = 3)
    (length : memLoad s.external (base+80+280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen)
    (mapping : let p := memLoad s.external (base+80+272) 64
      p.toNat % 4096 = 0 ∧ p.toNat + 7160352768 ≤ Memory.userLimit ∧
      (∀ r ∈ (heapEnv l).foreign, NumDisjoint (p,7160352768) r) ∧
      (∀ r ∈ H.regions, NumDisjoint (p,7160352768) r.range) ∧ Readable s.external p 7160352768) :
    WeightPrefix l H s base := by
  let grants := Allocation.all.map (fun a => (ptr a, a.bytes))
  have list : H.allocs = grants.reverse ++ old := recorded
  have pairwise := Calloc.allocs_disjoint inv
  rw [list] at pairwise
  have forward : grants.Pairwise (fun a b => NumDisjoint b a) :=
    List.pairwise_reverse.mp (List.pairwise_append.mp pairwise).1
  have pos (a : Allocation) : 0 < a.bytes := by
    cases a with
    | embedding => decide
    | descriptor f => cases f <;> decide
  refine ⟨?_, ?_, ?_, fd, length, mapping⟩
  · intro i hi
    rw [objectCell o i hi]
    refine .inr ⟨Allocation.all[i].bytes, ?_⟩
    rw [list]
    exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))
  · intro i hi j hj
    have ji : j < 10 := by omega
    rw [objectCell o i hi, objectCell o j ji]
    change ptr Allocation.all[i] ≠ 0 → ptr Allocation.all[i] ≠ ptr Allocation.all[j]
    intro _ same
    have disj := List.pairwise_iff_getElem.mp forward j i (by simpa [grants, Allocation.all] using ji) (by simpa [grants, Allocation.all] using hi) hj
    simp only [grants, List.getElem_map] at disj
    unfold NumDisjoint at disj
    simp only [Prod.fst, Prod.snd] at disj
    have eqNat := congrArg BitVec.toNat same
    have pi := pos Allocation.all[i]
    have pj := pos Allocation.all[j]
    omega
  · rw [objectCell o 9 (by decide)]
    exact nonzero _

set_option maxHeartbeats 1200000 in
/-- The mapper's native endpoint supplies the allocation witness and preserves
    every heap exclusion for the rounded checkpoint range in the keep list. -/
theorem Returned.weightPrefix {p o rs} (post : Returned p o rs)
    {l : Launch} {s : KernelState} {base : BitVec 64}
    (store : o.store = s.external) (env : p.env = heapEnv l)
    (object : word p.outer.args 7 = base + 80 + 32)
    (kept : (p.map,7160352768) ∈ keep p)
    (aligned : p.map.toNat % 4096 = 0)
    (cap : p.map.toNat + 7160352768 ≤ Memory.userLimit)
    (foreign : ∀ r ∈ (heapEnv l).foreign, NumDisjoint (p.map,7160352768) r)
    (cell : memLoad s.external (base+80+272) 64 = p.map)
    (fd : memLoad s.external (base+80+264) 32 = 3)
    (length : memLoad s.external (base+80+280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen) :
    ∃ H, HeapInv (heapEnv l) s.external H ∧ WeightPrefix l H s base := by
  obtain ⟨ptr, _, H, _, _, inv, _, heap, recorded, pointers, obj, _⟩ := post.weights
  have current : HeapInv (heapEnv l) s.external H := env ▸ store ▸ inv
  refine ⟨H, current, weightPrefixOfObject (map := p.map) ptr p.initial.allocs
    (object ▸ store ▸ obj) current recorded (fun a => (pointers a).1) fd length ?_⟩
  dsimp only
  rw [cell]
  exact ⟨aligned, cap, foreign, (heap.keepOff _ kept).1, store ▸ post.readable _ kept⟩

end ProvableZdr.Llama2c.MapWeights
