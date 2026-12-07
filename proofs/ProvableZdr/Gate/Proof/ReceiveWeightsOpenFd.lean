import LinuxUserProofs.VM.OpenFresh
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open scoped LinuxUserProofs.VM.FileTableOrder

private theorem installed_lookup (s : KernelState) (k : KernelData) (id : FileTableId) (fd : Nat)
    (file : OpenFile) (clo : Bool) {t : Task} {ft : FileTable}
    (pid : k.task? pid1 = some t) (tid : t.fileTable = id) (ftab : k.fileTables.get? id = some ft) :
    descriptorFile? {s with external := k.installOpenFile id fd file clo} pid1 fd = some file := by
  have proc : (k.installOpenFile id fd file clo).task? pid1 = some t := pid
  have tbl : (k.installOpenFile id fd file clo).fileTable? id = some (ft.insert fd ⟨k.freshOpenFile,clo⟩) := by
    change (k.fileTables.modify id _).get? id = _
    simp [show k.fileTables[id]? = some ft from ftab]
  unfold descriptorFile?
  simp only [proc,bind,Option.bind,tid,tbl]
  change ((ft.descriptors.insert fd _).get? fd).bind
      (fun desc => (k.openFiles.openFiles.insert k.freshOpenFile file).get? desc.openFileId) = some file
  simp [Std.TreeMap.getElem?_insert]

/-- A successful creating open installs its fresh regular file at precisely
the descriptor returned by the kernel reservation. -/
theorem weights_created_descriptor {s : KernelState} {rs : Open.Resources} {req : Open.Request}
    (reservation : DescriptorReservation rs.fileTable rs.descriptorLimit 0)
    {path parent name dir inode} (copied : Open.prepare s.external rs req = .ready path)
    (target : Open.lookup s.external rs req path = .creatable parent name dir)
    (fresh : s.external.FreshInode dir.device inode) {task : Task}
    (pid : s.external.task? pid1 = some task) (tableId : task.fileTable = rs.fileTableId)
    (table : s.external.fileTables.get? rs.fileTableId = some rs.fileTable) :
    let choice := Open.Choice.created reservation path copied parent name dir target inode fresh
    let eff := Open.effect s.external rs req choice
    ∃ f, descriptorFile? {s with external := eff.kernel} pid1 reservation.descriptor = some f ∧
      f.target = .file s.external.freshFile := by
  exact ⟨_,installed_lookup s _ rs.fileTableId reservation.descriptor _ _ pid tableId table,rfl⟩

end ProvableZdr.Gate.Proof.Receive
