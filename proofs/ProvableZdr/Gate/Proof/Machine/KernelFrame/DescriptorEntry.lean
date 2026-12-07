import ProvableZdr.Gate.Proof.Machine.ChildDescriptors
import ProvableZdr.Gate.Proof.Files.SocketClose
import LinuxUserProofs.Process.CloseFrame
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A task's descriptor still names a present open description. Its payload can change. -/
def ResolvedEntry (k : KernelData) (tid : Tid) (fd : Nat) (entry : DescriptorEntry) : Prop :=
  ∃ t table f, k.task? tid = some t ∧ k.fileTable? t.fileTable = some table ∧
    table.descriptors.get? fd = some entry ∧ k.openFiles.openFiles.get? entry.openFileId = some f

/-- The three engine descriptors survive in a live engine or pass through its installing exec. -/
def EngineDescriptorFrame (s : KernelState) (k : KernelData) (exec : Tid → Prop) : Prop :=
  ∀ tid task, tid ≠ pid1 → k.task? tid = some task → (∀ w, task.phase ≠ .exiting w) →
    childExecutable {s with external := k} tid = some 4 →
    ((∃ b, s.external.task? tid = some b ∧ (∀ w, b.phase ≠ .exiting w) ∧
        childExecutable s tid = some 4) ∧
      ∀ fd ∈ [0,1,2], ∀ e, ResolvedEntry s.external tid fd e → ResolvedEntry k tid fd e) ∨
    (exec tid ∧ ∀ fd ∈ [0,1,2], ∀ e, ResolvedEntry s.external tid fd e →
      e.closeOnExec = false → ResolvedEntry k tid fd e)

/-- Slot and open-description persistence indexed by the descriptor table itself. -/
def TableEntry (k : KernelData) (id : FileTableId) (fd : Nat) (e : DescriptorEntry) : Prop :=
  ∃ table, k.fileTable? id = some table ∧ table.descriptors.get? fd = some e ∧
    (k.openFiles.openFiles.get? e.openFileId).isSome = true

def EntriesKept (k u : KernelData) : Prop :=
  ∀ id fd e, TableEntry k id fd e → TableEntry u id fd e

theorem resolved_iff {k tid fd e} : ResolvedEntry k tid fd e ↔
    ∃ t, k.task? tid = some t ∧ TableEntry k t.fileTable fd e := by
  constructor
  · rintro ⟨t, table, f, hit, tab, slot, file⟩
    exact ⟨t, hit, table, tab, slot, Option.isSome_of_eq_some file⟩
  · rintro ⟨t, hit, table, tab, slot, file⟩
    obtain ⟨f, live⟩ := Option.isSome_iff_exists.mp file
    exact ⟨t, table, f, hit, tab, slot, live⟩

namespace EntriesKept

theorem refl (k : KernelData) : EntriesKept k k := fun _ _ _ h => h

theorem trans {k m u} (a : EntriesKept k m) (b : EntriesKept m u) : EntriesKept k u :=
  fun id fd e h => b id fd e (a id fd e h)

theorem of_tables {k u : KernelData} (tables : u.fileTables = k.fileTables)
    (opened : ∀ id, (k.openFiles.openFiles.get? id).isSome = true →
      (u.openFiles.openFiles.get? id).isSome = true) : EntriesKept k u := by
  rintro id fd e ⟨table, tab, slot, file⟩
  exact ⟨table, by simpa only [KernelData.fileTable?, tables] using tab, slot, opened _ file⟩

theorem same {k u : KernelData} (tables : u.fileTables = k.fileTables := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) : EntriesKept k u :=
  of_tables tables (fun _ h => files ▸ h)

theorem mapEpolls (table : OpenFileTable) (f : Epoll.State → Epoll.State) (id : OpenFileId) :
    ((table.mapEpolls f).openFiles.get? id).isSome = (table.openFiles.get? id).isSome := by
  simp [OpenFileTable.mapEpolls, Std.TreeMap.getElem?_map]

private theorem released_present {k : KernelData} {id closing : OpenFileId}
    (noKvm : VM.NoKvm k) (ne : closing ≠ id) (was : (k.openFiles.openFiles.get? id).isSome = true) :
    ((VM.releasedFileResources k closing).openFiles.openFiles.get? id).isSome = true := by
  have erased : ((k.openFiles.erase closing).openFiles.get? id).isSome = true := by
    unfold OpenFileTable.erase
    rw [mapEpolls]
    have cmp : compare closing id ≠ .eq := fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq)
    simpa only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, cmp, ↓reduceIte] using was
  unfold VM.releasedFileResources
  rw [VM.releaseDriver_noKvm noKvm]
  have drop (m : KernelData) : m.dropUnopenedPipes.openFiles = m.openFiles := rfl
  rw [drop]
  repeat' split
  all_goals first
    | exact erased
    | exact (mapEpolls _ _ _).trans ((mapEpolls _ _ _).trans erased)

theorem releasePure {k : KernelData} (closing : OpenFileId) (noKvm : VM.NoKvm k) :
    EntriesKept k (k.releaseOpenFile closing) := by
  rintro id fd e ⟨table, tab, slot, was⟩
  have tables := (Quiet.releaseOpenFile_quiet k closing).tables
  refine ⟨table, by simpa only [KernelData.fileTable?, tables] using tab, slot, ?_⟩
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact was
  · rename_i unused
    have held := TwoProcessFrame.held_of_descriptor k tab slot
    have file := released_present noKvm (closing := closing) (id := e.openFileId)
      (fun eq => unused (eq ▸ held)) was
    split
    all_goals exact file

theorem releaseOpenFile {k u : KernelData} {closing es}
    (noKvm : VM.NoKvm k) (_sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileE closing = .ok (u, es)) : EntriesKept k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact releasePure closing noKvm

theorem releaseChecked {k u : KernelData} {closing es}
    (noKvm : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE closing = .ok (u, es)) : EntriesKept k u := by
  rw [KernelData.releaseOpenFileCheckedE_eq] at ran
  split at ran <;> first | contradiction | exact releaseOpenFile noKvm sockets ran

end EntriesKept
end ProvableZdr.Gate.Proof.KernelFrame
