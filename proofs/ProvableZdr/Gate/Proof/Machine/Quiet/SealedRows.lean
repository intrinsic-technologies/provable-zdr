import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerFrame
import ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA

/-! # Sealing obligations of the raw handlers that may change the files

`HandlerTables.files` gives the seal only for rows whose footprint keeps the files. The rows
that may change them and that the gate permits are `write` (1), `open` (2), `mmap` (9),
`writev` (20) and `exit_group` (231). `SealedFileRows` is the raw-handler frame for the first
four; an `mmap` is anonymous or private, which the callers discharge at
reached states. `exit_group` goes through `ExitEffects`. The rows keep `VM.NoKvm`, so the
driver sweep after the call is the identity; `open` keeps it because no inode is a KVM device
(`NoKvmDevice`, which holds at every reached state by `noKvmDevice_of_history`). -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- An `mmap` whose flags are anonymous (`MAP_ANONYMOUS`) or private (`MAP_PRIVATE`). -/
def MmapPrivate (raw : RawArguments) : Prop :=
  raw.arg4 &&& 0x20 ≠ 0 ∨ raw.arg4 &&& 0xf = 2

/-- `write`, `open`, `mmap` (anonymous or private) and `writev` keep the pages sealed and the
absence of KVM objects. -/
def SealedFileRows : Prop :=
  ∀ number handler, catalog.lookup number = some handler → number.toNat ∈ [1, 2, 9, 20] →
    ∀ (raw : RawArguments) {ctx last : Context} {out},
      (number.toNat = 9 → MmapPrivate raw) →
      (handler raw).run ctx = .ok (out, last) →
      FilePagesSealed ctx.kernel → VM.NoKvm ctx.kernel → NoKvmDevice ctx.kernel →
        FilePagesSealed last.kernel ∧ VM.NoKvm last.kernel

end ProvableZdr.Gate.Proof.Quiet
