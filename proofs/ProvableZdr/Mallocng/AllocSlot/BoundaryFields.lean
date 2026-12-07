import ProvableZdr.Mallocng.AllocSlot.NestedSentinels
import ProvableZdr.Mallocng.Layout
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Mallocng.AllocSlot
open X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes AllInjective NumDisjoint)

private theorem boundaryNat {base : BitVec 64} {stride i count : Nat}
    (limit : base.toNat + (16 + stride*count) ≤ Memory.userLimit) (le : i ≤ count) :
    (boundaryAt base stride i).toNat = base.toNat + 12 + stride*i := by
  have le' := Nat.mul_le_mul_left stride le
  unfold Memory.userLimit at limit
  have first : (base+12).toNat = base.toNat+12 := toNat_add_small (c := 12) (by omega)
  rw [boundaryAt, toNat_add_small (by omega), first]

theorem boundaryWritable {m base stride count} (area : Writable image.code m base (16 + stride*count))
    {i : Nat} (le : i ≤ count) : Writable image.code m (boundaryAt base stride i) 1 := by
  have addr := boundaryNat area.1 le
  have bound := Nat.mul_le_mul_left stride le
  exact area.sub (by omega) (by omega)

private theorem memBoundaryWrites {base : BitVec 64} {stride n i : Nat} {w : ProvableZdr.Llama2c.Range}
    (mem : w ∈ boundaryWrites base stride n i) :
    ∃ j, i ≤ j ∧ j < i+n ∧ w = (boundaryAt base stride j,1) := by
  induction n generalizing i with
  | zero => exact False.elim (List.not_mem_nil mem)
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨i, Nat.le_refl _, by omega, rfl⟩
    · obtain ⟨j,lo,hi,e⟩ := ih tail
      exact ⟨j,by omega,by omega,e⟩

private theorem clearReads {base : BitVec 64} {stride count : Nat} (nonzero : 0 < stride)
    (m : KernelData) (inj : AllInjective m) (area : Writable image.code m base (16+stride*count))
    (n i j : Nat) (hi : i+n ≤ count+1) (lo : i ≤ j) (site : j < i+n) :
    memLoad (clearBoundaries base stride n i m) (boundaryAt base stride j) 8 = 0 := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    let a := boundaryAt base stride i
    let m' := memStore m a (0 : BitVec 8)
    have first : KeptBytes m m' [(a,1)] := .store _ _ _
    have inj' := inj.of_space first.space
    have area' : Writable image.code m' base (16+stride*count) := area.memStore _ _
    by_cases eq : i = j
    · subst j
      have wi : Writable image.code m a 1 := boundaryWritable area (by omega)
      have byte : memLoad m' a 8 = 0 := memLoad_memStore_kernel image.code m a (by decide) (by decide) _ wi
      have rest := clearBoundaries_kept m' base stride n (i+1)
      refine (rest.load_disj inj' wi.1 ?_).trans byte
      intro w hw
      obtain ⟨k,lk,hk,rfl⟩ := memBoundaryWrites hw
      have ak := boundaryNat area.1 (by omega : k ≤ count)
      have ai := boundaryNat area.1 (by omega : i ≤ count)
      have ord := Nat.mul_lt_mul_of_pos_left (by omega : i < k) nonzero
      have upper := Nat.mul_le_mul_left stride (by omega : k ≤ count)
      have limit := area.1
      exact ⟨by dsimp; omega, .inl (by dsimp [a]; omega)⟩
    · exact ih m' inj' area' (i+1) (by omega) (by omega) (by omega)

/-- The sentinel fields required by HeapMem are zero in the state produced by the loop. -/
theorem nested_boundary_fields {base : BitVec 64} {stride count : Nat} (pos : 0 < stride)
    {m : KernelData} (inj : AllInjective m) (area : Writable image.code m base (16+stride*count))
    (read : Readable m base (16+stride*count))
    {g : Meta} (group : g.group = base) (width : g.stride = stride) (last : g.lastIdx+1 = count)
    (j : Nat) (idx : j ≤ g.lastIdx+1) :
    Field.Holds (clearBoundaries base stride (count+1) 0 m) ⟨g.slotStart j - 4,1,0⟩ := by
  have at_ : g.slotStart j - 4 = boundaryAt base stride j := by
    simp only [Meta.slotStart, Meta.storage, width, group, boundaryAt]
    bv_omega
  rw [at_]
  have addr := boundaryNat area.1 (by omega : j ≤ count)
  have bound := Nat.mul_le_mul_left stride (by omega : j ≤ count)
  have rw := clearBoundaries_kept m base stride (count+1) 0
  refine ⟨?_, ?_⟩
  · apply rw.readable
    exact read.sub (by dsimp; omega) (by dsimp; omega)
  · exact clearReads pos m inj area (count+1) 0 j (by omega) (by omega) (by omega)

end ProvableZdr.Mallocng.AllocSlot
