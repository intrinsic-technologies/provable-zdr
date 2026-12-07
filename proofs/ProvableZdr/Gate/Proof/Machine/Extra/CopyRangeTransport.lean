import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem pastEnd_single {k : KernelData} {space addr m access}
    (seen : k.mappingAt? space addr = some m) (allow : m.permissions.allows access = true)
    (gap : k.pastEndMayBeMapped m = true) : k.pastEndStop? space access addr 1 = some 0 := by
  obtain ⟨sp,found,mapped⟩ := Option.bind_eq_some_iff.mp seen
  have hole : m.backing = none := by
    have bits := (Bool.and_eq_true_iff.mp gap).1
    exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp bits).1
  have zeroReached : sp.accessiblePrefix k.backing access addr 1 = 0 := by
    unfold AddressSpace.accessiblePrefix
    split
    · rfl
    · cases n : BackingStore.pagesSpanned addr 1 <;>
        simp [AddressSpace.accessiblePrefix.go,show sp.mapping? (addr / BackingStore.pageSize) = some m from mapped,hole]
  simp [KernelData.pastEndStop?,found,zeroReached,mapped,gap,allow,guard]

/-- To transport a checked operand, it suffices to reflect hazardous mappings
at individual bytes. The prefix may have changed when stack pages were added. -/
theorem copyRanges_of_mapping {k u t access bs done left} (prior : copyRanges k t access bs done left)
    (reflect : ∀ b ∈ bs, ∀ i < b.length, ∀ m, u.mappingAt? t.space (b.address+i) = some m →
      m.permissions.allows access = true → u.pastEndMayBeMapped m = true →
      ∃ old, k.mappingAt? t.space (b.address+i) = some old ∧
        old.permissions.allows access = true ∧ k.pastEndMayBeMapped old = true) :
    copyRanges u t access bs done left := by
  refine ⟨prior.1,?_⟩
  intro b mem off len fits
  cases row : u.space? t.space with
  | none => simp [KernelData.pastEndStop?,row]
  | some sp =>
    simp only [KernelData.pastEndStop?,row]
    generalize nEq : sp.accessiblePrefix u.backing access (b.address+off) len = n
    by_cases short : n < len
    · cases mapped : sp.mappingAt? (b.address+off+n) with
      | none => simp [nEq,short,mapped,guard]
      | some m =>
        have harmless : (m.permissions.allows access && u.pastEndMayBeMapped m) = false := by
          apply Bool.eq_false_iff.mpr
          intro hazard
          obtain ⟨allow,gap⟩ := Bool.and_eq_true_iff.mp hazard
          obtain ⟨old,seen,accessed,bad⟩ := reflect b mem (off+n) (by omega) m
            (by simpa only [KernelData.mappingAt?,row,Option.bind_some,Nat.add_assoc] using mapped) allow gap
          have before := prior.2 b mem (off+n) 1 (by omega)
          have contrary := pastEnd_single seen accessed bad
          rw [before] at contrary
          contradiction
        simp only [bind,Option.bind,nEq,short,guard,pure,Pure.pure,ite_true,mapped,harmless,Bool.false_eq_true,ite_false,failure,Alternative.failure]
    · simp [nEq,short,guard]

end ProvableZdr.Gate.Proof.Extra.KernelStop
