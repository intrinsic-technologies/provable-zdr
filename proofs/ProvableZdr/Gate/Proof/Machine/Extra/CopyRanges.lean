import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A past-EOF stop at an interior offset is observable by a one-byte access at
that address. The mapping names no backing, so the allocated-page cursor is irrelevant. -/
private theorem oneByte {k : KernelData} {id : AddressSpaceId} {sp m a access}
    (space : k.space? id = some sp) (mapped : sp.mappingAt? a = some m)
    (bad : (m.permissions.allows access && k.pastEndMayBeMapped m) = true) :
    k.pastEndStop? id access a 1 = some 0 := by
  simp only [Bool.and_eq_true] at bad
  have past := bad.2
  simp only [KernelData.pastEndMayBeMapped, AddressSpace.Mapping.pastEnd, Bool.and_eq_true] at past
  have empty : m.backing = none := Option.isNone_iff_eq_none.mp past.1.1
  have only : sp.accessiblePrefix k.backing access a 1 = 0 := by
    change sp.mapping? (a / BackingStore.pageSize) = some m at mapped
    simp [AddressSpace.accessiblePrefix, BackingStore.pagesSpanned, AddressSpace.accessiblePrefix.go,
      mapped, empty]
  simp [KernelData.pastEndStop?, space, only, mapped, bad.1, bad.2, guard]

/-- The interval quantifier in `copyRanges` lets a passive task keep its copy
bounds across arbitrary backing writes when its address space and file system are preserved. -/
theorem copyRanges_of_space {k u : KernelData} {t v a bs done left}
    (old : copyRanges k t a bs done left) (space : u.space? v.space = k.space? t.space)
    (files : u.fileSystem = k.fileSystem) : copyRanges u v a bs done left := by
  refine ⟨old.1, ?_⟩
  intro b member offset length inRange
  cases sp : u.space? v.space with
  | none => simp [KernelData.pastEndStop?, sp]
  | some area =>
    let n := area.accessiblePrefix u.backing a (b.address + offset) length
    by_cases short : n < length
    · cases map : area.mappingAt? (b.address + offset + n) with
      | none => simp [KernelData.pastEndStop?, sp, show area.accessiblePrefix u.backing a (b.address + offset) length = n from rfl, short, map, guard]
      | some m =>
        have safe : (m.permissions.allows a && u.pastEndMayBeMapped m) = false := by
          apply Bool.eq_false_iff.mpr
          intro bad
          have before : (m.permissions.allows a && k.pastEndMayBeMapped m) = true := by
            simpa only [KernelData.pastEndMayBeMapped, files] using bad
          have hit := oneByte (space.symm.trans sp) map before
          have miss := old.2 b member (offset + n) 1 (by omega)
          rw [Nat.add_assoc] at hit
          rw [miss] at hit
          contradiction
        simp only [KernelData.pastEndStop?, sp,
          show area.accessiblePrefix u.backing a (b.address + offset) length = n from rfl,
          short, guard, ite_true, pure, Pure.pure, bind, Option.bind, map, safe,
          Bool.false_eq_true, ite_false, failure, Alternative.failure]
    · simp [KernelData.pastEndStop?, sp, show area.accessiblePrefix u.backing a (b.address + offset) length = n from rfl,
        short, guard]

/-- All six memory-carrying wait forms depend only on the passive task space and VFS. -/
theorem waitArgs_of_space {s u : KernelState} {id} {t v : Task} {entry wait}
    (space : u.external.space? v.space = s.external.space? t.space)
    (files : u.external.fileSystem = s.external.fileSystem) (old : waitArgs s id t entry wait) :
    waitArgs u id v entry wait := by
  cases wait <;> first | exact old | exact copyRanges_of_space old space files | skip
  case socket sock =>
    cases sock with
    | vsock v => cases v <;> first
        | exact old
        | exact copyRanges_of_space old space files
        | exact ⟨copyRanges_of_space old.1 space files,old.2⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
