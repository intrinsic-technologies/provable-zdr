import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Walk
import ProvableZdr.Gate.Proof.Machine.Quiet.FileRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # Kernel updates outside the task table, the descriptor tables and the selection

`Same k u` says `u` has the tasks, the descriptor tables and the selected task of `k`. Memory
stores, socket, pipe and epoll updates and the release of open files are of this kind.

The release lemmas are the `Quiet.OpenRelease` proofs (`Machine/Quiet/FileRelease.lean`),
replayed for these three components (copied). -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Quiet

/-- `u` has the tasks, the descriptor tables and the selected task of `k`. -/
structure Same (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  tables : u.fileTables = k.fileTables
  current : u.current = k.current

theorem Same.of_fields {k u : KernelData}
    (tasks : u.tasks = k.tasks := by rfl) (tables : u.fileTables = k.fileTables := by rfl)
    (current : u.current = k.current := by rfl) : Same k u := ⟨tasks, tables, current⟩

theorem Same.refl (k : KernelData) : Same k k := .of_fields

theorem Same.trans {a b c : KernelData} (ab : Same a b) (bc : Same b c) : Same a c :=
  ⟨bc.tasks.trans ab.tasks, bc.tables.trans ab.tables, bc.current.trans ab.current⟩

instance : Pre Same := ⟨Same.refl, fun ab bc => ab.trans bc⟩

theorem Same.of_stores {k u : KernelData} (h : KernelFrame.StoreEdits k u) : Same k u := by
  induction h with
  | refl => exact .refl _
  | page copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
    obtain ⟨_, _, _, _, eq⟩ := copied
    cases eq
    exact .of_fields
  | backing => exact .of_fields
  | trans _ _ a b => exact a.trans b

theorem Same.of_memory {k u : KernelData} (m : Procs.MemoryFrame k u) : Same k u := by
  cases m; exact .of_fields

theorem Same.copyToUser {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) :
    Same k u := .of_stores (.copy ok)

theorem Same.copyFilePages (k : KernelData) (sid address count) :
    Same k (k.copyFilePages sid address count) := .of_stores (.pages ..)

theorem Same.failedStore (k : KernelData) (addr n) : Same k (k.failedStore addr n) :=
  .of_stores (.failedStore ..)

theorem Same.grow (k : KernelData) (id addr count perm kind) :
    Same k (StackGrowth.grow k id addr count perm kind) := by
  unfold StackGrowth.grow; split <;> exact .of_fields

private def releaseView (k : KernelData) := (k.tasks, k.fileTables, k.current)

private theorem irq_release_view (k : KernelData) (vm : KvmVmId) :
    releaseView (k.releaseKvmVmIrqfds vm) = releaseView k := by
  have counter (u : KernelData) (fd : OpenFileId) :
      releaseView (u.consumeEventfdCounter fd).2 = releaseView u := by
    unfold KernelData.consumeEventfdCounter
    repeat first | rfl | split
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u => releaseView u = releaseView k) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (counter u reg.openFileId).trans before

private theorem driver_release (k : KernelData) (fd : OpenFileId) :
    Same k ((k.releaseDriverFile fd).releaseDriverReferences fd) := by
  have first : releaseView (k.releaseDriverFile fd) = releaseView k := by
    unfold KernelData.releaseDriverFile
    repeat first | rfl | exact irq_release_view _ _ | split
  have irq (u : KernelData) : releaseView (u.releaseEventfdIrqfd fd) = releaseView u := by
    unfold KernelData.releaseEventfdIrqfd
    exact List.foldlRecOn (motive := fun v => releaseView v = releaseView u) _ _ rfl
      (fun _ ih _ _ => ih)
  have io (u : KernelData) : releaseView (u.releaseEventfdIoeventfds fd) = releaseView u := by
    unfold KernelData.releaseEventfdIoeventfds
    exact List.foldlRecOn (motive := fun v => releaseView v = releaseView u) _ _ rfl
      (fun _ ih _ _ => ih)
  have both : releaseView ((k.releaseDriverFile fd).releaseDriverReferences fd) = releaseView k := by
    unfold KernelData.releaseDriverReferences
    repeat first | exact first | exact ((io _).trans (irq _)).trans first | split
  exact ⟨congrArg Prod.fst both, congrArg (fun x => x.2.1) both, congrArg (fun x => x.2.2) both⟩

theorem Same.notifyPipe (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    Same k (k.notifyPipeReaders id ev) ∧ Same k (k.notifyPipeWriters id ev) := by
  constructor <;> (first | unfold KernelData.notifyPipeReaders | unfold KernelData.notifyPipeWriters) <;>
    exact Same.of_fields

private theorem releaseFileResources_release (k : KernelData) (file : OpenFileId) :
    Same k (LinuxUserProofs.VM.releasedFileResources k file) := by
  unfold LinuxUserProofs.VM.releasedFileResources
  dsimp only
  have h0 : Same k { (k.releaseDriverFile file).releaseDriverReferences file with
      openFiles := ((k.releaseDriverFile file).releaseDriverReferences file).openFiles.erase file } :=
    (driver_release k file).trans Same.of_fields
  have hdrop (u : KernelData) : Same u u.dropUnopenedPipes := by
    unfold KernelData.dropUnopenedPipes; exact Same.of_fields
  refine (Same.trans h0 ?_).trans (hdrop _)
  repeat' first
    | exact Same.refl _
    | exact (Same.notifyPipe _ _ _).1.trans (Same.notifyPipe _ _ _).2
    | split

/-- The release of one description (the socket arm only erases a socket row). -/
theorem Same.releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    Same k (k.releaseOpenFile file) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact Same.refl _
  · split <;> exact (releaseFileResources_release k file).trans .of_fields

theorem Same.releaseOpenFile {k u : KernelData} {file es}
    (ok : k.releaseOpenFileE file = .ok (u, es)) : Same k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ok
  exact Same.releaseOpenFilePure k file

theorem Same.releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : Same k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact Same.releaseOpenFilePure k file

theorem Same.releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : Same k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ok
  exact KernelData.releaseFold_trans Same (Same.refl k)
    (fun g file h _ => h.trans (Same.releaseOpenFilePure g file)) fold

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
