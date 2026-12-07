import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.RunState.Layout
import ProvableZdr.Mallocng.Calloc.LiveBytes

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUserProofs Llama2c ProvableZdr.Llama2c.Main.Cleanup
open Mallocng hiding Field
open ProvableZdr.Llama2c.RunState (Field Pointers Installed record)

/-- The ten cells installed by the weights mapper, and the checkpoint mapping
recorded in that same transformer. The descriptor table is tracked by the caller. -/
structure WeightPrefix (l : Launch) (H : HeapState) (s : KernelState) (base : BitVec 64) : Prop where
  owns : ∀ i < 10, let p := transformerField s.external (base+80) i
    p = 0 ∨ ∃ n, (p,n) ∈ H.allocs
  distinct : ∀ i < 10, ∀ j < i, let p := transformerField s.external (base+80) i
    p ≠ 0 → p ≠ transformerField s.external (base+80) j
  classifier : transformerField s.external (base+80) 9 ≠ 0
  fd : memLoad s.external (base+80+264) 32 = 3
  length : memLoad s.external (base+80+280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  mapping : let p := memLoad s.external (base+80+272) 64
    p.toNat % 4096 = 0 ∧ p.toNat + 7160352768 ≤ Memory.userLimit ∧
    (∀ r ∈ (heapEnv l).foreign, NumDisjoint (p,7160352768) r) ∧
    (∀ r ∈ H.regions, NumDisjoint (p,7160352768) r.range) ∧ Readable s.external p 7160352768

private theorem distinctAllocations {E m H} (inv : HeapInv E m H) :
    H.allocs.Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold HeapState.allocs
  apply List.pairwise_filterMap.mpr
  have keys : H.slots.Pairwise (fun a b => (a.owner,a.idx) ≠ (b.owner,b.idx)) :=
    List.pairwise_map.mp inv.1.slotKeys
  apply keys.imp_of_mem
  intro a b ha hb different x hx y hy
  cases occ : a.occ with
  | group _ => simp [occ] at hx
  | user _ =>
    cases other : b.occ with
    | group _ => simp [other] at hy
    | user _ =>
      simp [occ] at hx; simp [other] at hy; subst x; subst y
      exact fun eq => different (Calloc.same_key_of_ptr inv ha hb eq)

private def successful (ptr : Pointers) (fs : List Field) := fs.filter (fun f => decide (ptr f ≠ 0))

private theorem recordList (ptr : Pointers) (fs : List Field) (old : List Range) :
    record ptr fs old = ((successful ptr fs).map (fun f => (ptr f,f.bytes))).reverse ++ old := by
  induction fs generalizing old with
  | nil => rfl
  | cons f fs ih =>
    change record ptr fs (if ptr f = 0 then old else (ptr f,f.bytes)::old) = _
    rw [ih]
    by_cases z : ptr f = 0
    · have no : decide (ptr f ≠ 0) = false := by rw [z]; decide
      simp only [successful,List.filter_cons,no,Bool.false_eq_true,ite_false,ite_eq_left z]
    · have selected : decide (ptr f ≠ 0) = true := decide_eq_true z
      simp only [successful,List.filter_cons,selected,ite_true,ite_eq_right z,List.map_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append]

private def stateField (k : Nat) : Field := (Field.all[k]?).getD .x

private theorem fieldIndex (k : Nat) (bound : k < 16) : (stateField k).ctorIdx = k :=
  (by decide : ∀ i : Fin 16, (stateField i.val).ctorIdx = i.val) ⟨k,bound⟩

private theorem cellAt {m obj ptr} (installed : Installed m (obj+136) ptr)
    {i : Nat} (lo : 10 ≤ i) (hi : i < 26) :
    transformerField m obj i = ptr (stateField (i-10)) := by
  have eqn := installed.slot (stateField (i-10))
  rw [Field.offset,fieldIndex _ (by omega)] at eqn
  have addr : obj + BitVec.ofNat 64 (136+8*(i-10)) =
      obj+136+BitVec.ofNat 64 (8*(i-10)) := by bv_omega
  simpa [transformerField, show ¬i<2 by omega, show ¬i<9 by omega, show i≠9 by omega, addr] using eqn

private theorem separatedFields {ptr : Pointers} {fs : List Field}
    (separate : fs.Pairwise (fun a b => ptr b ≠ ptr a)) {a b : Field}
    (ha : a ∈ fs) (hb : b ∈ fs) (different : a ≠ b) : ptr a ≠ ptr b := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp separate
    by_cases ea : a = f
    · have eb : b ≠ f := fun eqn => different (ea.trans eqn.symm)
      exact ea ▸ (head b ((List.mem_cons.mp hb).resolve_left eb)).symm
    · have ina := (List.mem_cons.mp ha).resolve_left ea
      by_cases eb : b = f
      · exact eb ▸ head a ina
      · exact ih tail ina ((List.mem_cons.mp hb).resolve_left eb)

/-- Assemble the transformer's return view from the preserved weight cells, the
sixteen installed state cells and their allocation ledger. The mapping separation
at return comes from protecting the checkpoint range through the calloc calls. -/
theorem WeightPrefix.transformer {l initial H s base ptr}
    (weights : WeightPrefix l initial s base)
    (object : reg s .rbx = base+80) (descriptor : Musl.Stdio.DescriptorIs s.external 3 (.file l.ports.model))
    (installed : Installed s.external (base+80+136) ptr) (heap : HeapInv (heapEnv l) s.external H)
    (allocs : H.allocs = record ptr Field.all initial.allocs)
    (mapping : ∀ r ∈ H.regions,
      NumDisjoint (memLoad s.external (base+80+272) 64,7160352768) r.range) :
    Transformer l H s base := by
  rw [recordList] at allocs
  have parts := List.pairwise_append.mp (allocs ▸ distinctAllocations heap)
  have fields := List.pairwise_map.mp (List.pairwise_reverse.mp parts.1)
  have fresh {f} (nz : ptr f ≠ 0) : f ∈ successful ptr Field.all := by
    apply List.mem_filter.mpr
    exact ⟨by cases f <;> decide,decide_eq_true nz⟩
  have member {f} (nz : ptr f ≠ 0) :
      (ptr f,f.bytes) ∈ ((successful ptr Field.all).map (fun g => (ptr g,g.bytes))).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨f,fresh nz,rfl⟩)
  obtain ⟨aligned,limit,foreign,_,read⟩ := weights.mapping
  refine ⟨object,?_,?_,weights.classifier,weights.fd,descriptor,weights.length,
    aligned,limit,foreign,mapping,read⟩
  · intro i hi
    by_cases before : i < 10
    · rcases weights.owns i before with z | ⟨n,owned⟩
      · exact Or.inl z
      · exact Or.inr ⟨n,allocs ▸ List.mem_append_right _ owned⟩
    · rw [cellAt installed (by omega : 10 ≤ i) hi]
      by_cases z : ptr (stateField (i-10)) = 0
      · exact Or.inl z
      · exact Or.inr ⟨_,allocs ▸ List.mem_append_left _ (member z)⟩
  · intro i hi j hj
    dsimp only
    intro nz
    by_cases before : i < 10
    · exact weights.distinct i before j hj nz
    have atI := cellAt installed (by omega : 10 ≤ i) hi
    rw [atI] at nz ⊢
    by_cases older : j < 10
    · rcases weights.owns j older with z | ⟨n,owned⟩
      · exact z ▸ nz
      · exact parts.2.2 _ (member nz) _ owned
    · rw [cellAt installed (by omega : 10 ≤ j) (by omega : j < 26)]
      by_cases z : ptr (stateField (j-10)) = 0
      · exact z ▸ nz
      · apply separatedFields fields (fresh nz) (fresh z)
        intro eqn
        have eqIdx := congrArg ProvableZdr.Llama2c.RunState.Field.ctorIdx eqn
        rw [fieldIndex _ (by omega),fieldIndex _ (by omega)] at eqIdx
        omega

end ProvableZdr.Llama2c.Composition.Concrete
