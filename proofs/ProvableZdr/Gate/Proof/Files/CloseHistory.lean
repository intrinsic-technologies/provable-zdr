import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Proof.Files.OpenMetadata
import ProvableZdr.Gate.Proof.Files.GeneratedFrame
import ProvableZdr.Gate.Proof.Files.OutsideTask
import ProvableZdr.Gate.Proof.Files.CloseReferences
import ProvableZdr.Gate.Proof.Files.ReleaseTables
import ProvableZdr.Gate.Proof.Files.MetadataOpen

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Descriptor removal and the last VSOCK close can emit events and remove
a socket. Both preserve the inode tree, task table and filesystem contexts. -/
theorem close_dispatch_tables {k raw answers cpu result} (prior : OnlyVsockSockets k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok result) :
    result.kernel.fileSystem = k.fileSystem ∧ result.kernel.tasks = k.tasks ∧
    result.kernel.fsContexts = k.fsContexts ∧ ∃ v, result.outcome = .returns v := by
  have which : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,_,_,body,out,sweep,eq⟩ := dispatch_return which ran
  have table : (last.kernel.fileSystem,last.kernel.tasks,last.kernel.fsContexts) =
      (k.fileSystem,k.tasks,k.fsContexts) := by
    obtain same | ⟨tab,dsc,fd,events,release⟩ := close_run_release _ body
    · rw [same]
    · exact release_checked_tables (k := k.modifyFileTable tab (·.erase dsc)) prior release
  rw [eq]
  exact ⟨(driver_frame sweep).2.1.trans (congrArg Prod.fst table),
    (driver_tasks sweep).trans (congrArg (fun p => p.2.1) table),
    (driver_fs_contexts sweep).trans (congrArg (fun p => p.2.2) table),v,out⟩

end ProvableZdr.Gate.Proof.Files
