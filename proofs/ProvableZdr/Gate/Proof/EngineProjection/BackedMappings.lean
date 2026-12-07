import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

/-! `BackedFileMappings` and its copy bound, below the history induction: the first pipe write pass
(`FirstWriteChunks`) reads them without the vector-import chain. Moved from `CopyBounds`. -/

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.KernelStop

/-- At each address, a file-backed mapping has an actual data page. -/
def BackedFileMappings (k : KernelData) (sid : AddressSpaceId) : Prop :=
  ∀ addr m, k.mappingAt? sid addr = some m → m.pastEnd = false

theorem BackedFileMappings.copy {k sid} (backed : BackedFileMappings k sid)
    (access : AddressSpace.Access) (addr len : Nat) : k.pastEndStop? sid access addr len = none := by
  cases atSpace : k.space? sid with
  | none => simp [KernelData.pastEndStop?,atSpace]
  | some sp =>
    unfold KernelData.pastEndStop?
    simp only [atSpace]
    let n := sp.accessiblePrefix k.backing access addr len
    by_cases short : n < len
    · cases mapped : sp.mappingAt? (addr+n) with
      | none => simp [show sp.accessiblePrefix k.backing access addr len = n from rfl,short,mapped,guard]
      | some m =>
        have no := backed (addr+n) m (by simpa only [KernelData.mappingAt?,atSpace,Option.bind_some] using mapped)
        simp [show sp.accessiblePrefix k.backing access addr len = n from rfl,short,mapped,guard,
          KernelData.pastEndMayBeMapped,no]
    · simp [show sp.accessiblePrefix k.backing access addr len = n from rfl,short,guard]

end ProvableZdr.Gate.Proof.EngineProjectionCases
