import ProvableZdr.Gate.Contracts.Cleanup.SignalState
import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.OpenFresh

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs
open scoped LinuxUserProofs.VM.FileTableOrder

private theorem release_tables {k : KernelData} (safe : VM.NoKvm k) (id : OpenFileId) :
    (VM.releasedFileResources k id).fileTables = k.fileTables := by
  simp only [VM.releasedFileResources, VM.releaseDriver_noKvm safe id]
  repeat' split
  all_goals rfl

private theorem closed_table {k : KernelData} {t : Task} {table : FileTable}
    (safe : VM.NoKvm k) (lookup : k.fileTable? t.fileTable = some table) (fd : Nat) (id : OpenFileId) :
    (VM.closeKernel k t fd id).fileTable? t.fileTable = some (table.erase fd) := by
  let closed := k.modifyFileTable t.fileTable (·.erase fd)
  have atTable : closed.fileTable? t.fileTable = some (table.erase fd) := by
    change (k.fileTables.modify t.fileTable _).get? t.fileTable = _
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self, ←Std.TreeMap.get?_eq_getElem?]
    change k.fileTables.get? t.fileTable = some table at lookup
    rw [lookup, Option.map_some]
  change (if closed.openFileHeld id then closed else VM.releasedFileResources closed id).fileTable? t.fileTable = _
  split
  · exact atTable
  · change (VM.releasedFileResources closed id).fileTable? _ = _
    have noKvm : VM.NoKvm closed := ⟨safe.files,safe.vms⟩
    simpa only [KernelData.fileTable?,release_tables noKvm] using atTable

private theorem close_log {k : KernelData} (safe : VM.NoKvm k) (t : Task) (fd id) :
    (VM.closeKernel k t fd id).drivers.nsmRequests = k.drivers.nsmRequests := by
  let closed := k.modifyFileTable t.fileTable (·.erase fd)
  have safe' : VM.NoKvm closed := ⟨safe.files,safe.vms⟩
  change (if closed.openFileHeld id then closed else VM.releasedFileResources closed id).drivers.nsmRequests = _
  split
  · rfl
  · simp only [VM.releasedFileResources,VM.releaseDriver_noKvm safe' id]
    repeat' split
    all_goals rfl

end ProvableZdr.Gate.Proof.Cleanup
