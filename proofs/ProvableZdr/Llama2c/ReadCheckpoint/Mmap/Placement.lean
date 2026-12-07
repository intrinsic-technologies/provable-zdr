import ProvableZdr.Llama2c.Musl.Mman.Mmap
import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Spec.Llama2c.Basic

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open LinuxUser LinuxUserProofs LinuxUser.Syscalls.Memory
open ProvableZdr.Spec.Llama2c

abbrev lengthWord : BitVec 64 := BitVec.ofNat 64 ckptLen
def arguments (fd : BitVec 64) : Mmap.Arguments := ⟨0, lengthWord, 1, 2, fd, 0⟩
def fileRange (base : BitVec 64) : Llama2c.Range := (base, ckptLen)

/-- The kernel's nonfixed address witness for the release-length file mapping. -/
structure Placement (sp : AddressSpace) (base : BitVec 64) : Prop where
  aligned : base.toNat % 4096 = 0
  syscallBound : base.toNat + Syscalls.Memory.Range.byteLength lengthWord ≤ AddressSpace.userAddressLimit
  fresh : sp.Unmapped (base.toNat / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount lengthWord)

theorem Placement.low {sp base} (h : Placement sp base) :
    base.toNat + Syscalls.Memory.Range.byteLength lengthWord ≤ LinuxUserProofs.Memory.userLimit :=
  Nat.le_trans h.syscallBound (by decide)

theorem placementOfCandidate {fd sp m dest} (candidate : (arguments fd).Candidate sp m dest) :
    Placement sp (BitVec.ofNat 64 dest) ∧ (BitVec.ofNat 64 dest).toNat = dest := by
  have fixed : (arguments fd).fixed = false := (by decide : (arguments 0).fixed = false)
  have limit : (arguments fd).addressLimit = 2^47 - 4096 := (by decide : (arguments 0).addressLimit = _)
  have size : Syscalls.Memory.Range.byteLength lengthWord = 7160352768 := by decide
  unfold Mmap.Arguments.Candidate at candidate
  rw [fixed, ite_eq_right (by decide : ¬false = true)] at candidate
  change (if 0 < Syscalls.Memory.Range.byteLength lengthWord ∧
      Syscalls.Memory.Range.byteLength lengthWord ≤ (arguments fd).addressLimit then _ else True) at candidate
  rw [ite_eq_left (by rw [size, limit]; decide)] at candidate
  obtain ⟨-, aligned, low, fresh⟩ := candidate
  change dest + Syscalls.Memory.Range.byteLength lengthWord ≤ (arguments fd).addressLimit at low
  rw [limit] at low
  have eq : (BitVec.ofNat 64 dest).toNat = dest := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by rwa [eq], ?_, by rwa [eq]⟩, eq⟩
  rw [eq]; exact low

def outside (base : BitVec 64) := Basic.Space.Outside (base.toNat / BackingStore.pageSize)
  (Syscalls.Memory.Range.pageCount lengthWord)

theorem Placement.oldOutside {sp base} (h : Placement sp base) {x : Nat}
    (mapped : sp.mappingAt? x ≠ none) : outside base x := by
  cases hp : sp.mappingAt? x with
  | none => exact (mapped hp).elim
  | some m => exact Musl.Mman.outside_of_unmapped h.fresh hp

theorem Placement.insideRounded {sp base} (h : Placement sp base) {x : Nat} (lo : base.toNat ≤ x)
    (hi : x < base.toNat + 7160352768) : ¬outside base x := by
  have pages : Syscalls.Memory.Range.pageCount lengthWord = 1748133 := by decide
  have aligned := h.aligned
  unfold outside Basic.Space.Outside
  rw [pages]
  unfold BackingStore.pageSize
  omega

/-- An accepted nonfixed placement misses every nonempty range mapped at entry. -/
theorem Placement.roundedApart {sp : AddressSpace} {base p : BitVec 64} {n : Nat} (placement : Placement sp base)
    (pos : 0<n) (mapped : ∀ i<n, sp.mappingAt? (p.toNat+i)≠none) : NumDisjoint (base,7160352768) (p,n) := by
  change base.toNat+7160352768 ≤ p.toNat ∨ p.toNat+n ≤ base.toNat
  apply Classical.byContradiction
  intro overlap
  let x := max base.toNat p.toNat
  have left : base.toNat ≤ x := Nat.le_max_left ..
  have right : p.toNat ≤ x := Nat.le_max_right ..
  have inFile : x < base.toNat+7160352768 := by dsimp only [x]; omega
  have inRange : x < p.toNat+n := by dsimp only [x]; omega
  have hit := mapped (x-p.toNat) (by omega)
  rw [show p.toNat+(x-p.toNat)=x by omega] at hit
  exact placement.insideRounded left inFile (placement.oldOutside hit)

theorem Placement.inside {sp base} (h : Placement sp base) {x : Nat} (lo : base.toNat ≤ x)
    (hi : x < base.toNat + ckptLen) : ¬outside base x :=
  h.insideRounded lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left (by decide : ckptLen≤7160352768) _))

theorem Placement.rangeApart {sp : AddressSpace} {base p : BitVec 64} {n : Nat} (placement : Placement sp base)
    (pos : 0<n) (mapped : ∀ i<n, sp.mappingAt? (p.toNat+i)≠none) : NumDisjoint (fileRange base) (p,n) := by
  rcases placement.roundedApart pos mapped with lo|hi
  · exact Or.inl (Nat.le_trans (Nat.add_le_add_left (by decide : ckptLen≤7160352768) _) lo)
  · exact Or.inr hi

/-- Separation for the full rounded VMA used in WeightsSlot.provenance. -/
theorem Placement.roundedHeap {E k H base} (placement : Placement (Memory.space k) base)
    (heap : Mallocng.HeapInv E k H) :
    (∀ r ∈ E.foreign, NumDisjoint (base,7160352768) r) ∧
    (∀ r ∈ H.regions, NumDisjoint (base,7160352768) r.range) := by
  constructor
  · intro r member
    obtain ⟨positive,mapped⟩ := heap.2.2.foreignMapped r member
    exact placement.roundedApart positive mapped
  · intro r member
    apply placement.roundedApart (heap.regionPos member)
    intro i hi
    exact heap.regionMapped member (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)

theorem Placement.heapApart {E k H base} (p : Placement (Memory.space k) base)
    (heap : Mallocng.HeapInv E k H) {r} (member : r ∈ H.regions) :
    NumDisjoint (fileRange base) r.range := by
  apply p.rangeApart (heap.regionPos member)
  intro i hi
  exact heap.regionMapped member (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)

/-- The pre-mapping foreign ranges miss the entire rounded VMA, including
the unused bytes of its last page. Keep this fact until munmap. -/
theorem Placement.foreignOutside {E k H base} (p : Placement (Memory.space k) base)
    (heap : Mallocng.HeapInv E k H) : ∀ r ∈ E.foreign, Basic.Space.Covers (outside base) r.1 r.2 :=
  fun r member i hi => p.oldOutside ((heap.2.2.foreignMapped r member).2 i hi)

theorem foreignAfterFrame {E : Mallocng.HeapEnv} {before after base}
    (old : Mallocng.RangesMapped before E.foreign)
    (away : ∀ r ∈ E.foreign, Basic.Space.Covers (outside base) r.1 r.2)
    (frame : Basic.Space.Frame before after (outside base)) : Mallocng.RangesMapped after E.foreign := by
  intro r member
  refine ⟨(old r member).1, fun i hi => ?_⟩
  rw [frame.mappings _ (away r member i hi)]
  exact (old r member).2 i hi

/-- The witness C can carry from one allocator return to its next call. -/
structure Kept (m : KernelData) (H : Mallocng.HeapState) (base : BitVec 64) : Prop where
  apart : ∀ r ∈ H.regions, NumDisjoint (fileRange base) r.range
  readable : Readable m base ckptLen

theorem keptAfterHeap {c o H base depth request} (post : Mallocng.HeapPost c o H depth request) (inKeep : fileRange base ∈ c.keep) :
    Kept o.store H base :=
  ⟨(post.keepAfter _ inKeep).1, (post.keepAfter _ inKeep).2⟩

theorem foreignAfterMunmap {E : Mallocng.HeapEnv} {k t sp base}
    (old : Mallocng.RangesMapped k E.foreign)
    (away : ∀ r ∈ E.foreign, Basic.Space.Covers (outside base) r.1 r.2)
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
    (valid : Basic.Space.RegionsOk sp) (reply : Munmap.Choice sp ⟨base,lengthWord⟩) :
    Mallocng.RangesMapped (Munmap.effect k t.space ⟨base,lengthWord⟩ reply).kernel E.foreign :=
  foreignAfterFrame old away (Basic.Space.munmap cur found valid ⟨base,lengthWord⟩ reply)

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap
