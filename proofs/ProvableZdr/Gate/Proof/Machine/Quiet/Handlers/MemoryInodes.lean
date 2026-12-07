import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Sealed
import ProvableZdr.Gate.Proof.Machine.Quiet.RunInodes

/-! # `Quiet.MemoryInodes`

The kernel's user-memory stores and stack growth keep the file system tree, every file byte and
the five clauses of `FilePagesSealed`: allocated file pages, covering regions that show their file,
stored backings below the allocation cursor, nonempty regions disjoint in key order, and no region
mapping a file shared (for a growth, when the seal shows that its kind maps no file shared). Stack
growth also keeps `VM.NoKvm`. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- **`Quiet.MemoryInodes`.** -/
theorem memoryInodes : MemoryInodes where
  stores := fun h => sealed_stores h
  growth := fun k id start count perm kind nk sealed free =>
    let ⟨io, post⟩ := sealed_grow k id start count perm kind nk sealed
    ⟨io, post, noKvm_grow free id start count perm kind⟩

end ProvableZdr.Gate.Proof.Quiet.Handlers
