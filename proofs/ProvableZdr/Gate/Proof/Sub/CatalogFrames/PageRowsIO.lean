import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO

/-! # Page rows: the I/O rows 0, 1, 19, 20

No new walk: the copied I/O walk `ExactIO.dispatch_with` (`Sub/PhaseWindows/ExactIODispatch.lean`)
run with the property `IsoPlain`, the isolation and the page bounds plus
`ChildReadsIO.Space0Plain` (space 0 has no file regions, so file synchronization and copy-on-write
repair never touch it). The instances are adapted from `Sub/PhaseWindows/ChildReadsIO.lean:257-300`
(`childReadsBody`, `childReadsEdits`), with the `IsolationProof.Keeps` edits in place of
`ParentReads`. The file-write page frames are `ParentFileMemory.sync` and
`ParentFileMemory.writeFile`. Why not a catalog frame: no catalog frame states the spaces, the
backing store or the task spaces (`PageRows.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame
open Sub.ExecIsolation.IsolationProof Sub.PhaseWindows Sub.ChildExecPath

/-- The isolation and the page bounds, with space 0 free of file regions. -/
def IsoPlain (k : KernelData) : Prop := Isolated k ∧ ChildReadsIO.Space0Plain k

/-- A native filesystem update that keeps the contents. Adapted from
`Sub/PhaseWindows/ChildReadsIO.lean:60-66` (`reads_of_contents`). -/
theorem contents_step {k u : KernelData} (tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces)
    (store : u.backing = k.backing) (contents : u.fileSystem.contents = k.fileSystem.contents) :
    PageStep k u :=
  (ParentFileMemory.storage tasks spaces (Nat.le_of_eq (congrArg BackingStore.nextPage store).symm)
    (fun pb mem => by
      obtain ⟨id, c, got, hp⟩ := ParentFileMemory.fs_page.mp mem
      exact .inl (ParentFileMemory.fs_page.mpr ⟨id, c, contents ▸ got, hp⟩))
    (fun _ _ _ _ => by rw [store])).pages

instance isoPlainBody : ExactWalk.BodyCore IsoPlain where
  tables {k u} h tasks spaces fs backing _ _ _ _ :=
    ⟨(Keeps.same (.of_frame (.of_tables spaces fs
      (fun _ t hit => ⟨t, by simpa only [KernelData.task?, tasks] using hit, rfl⟩)
      (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)))
      (by change u.spaces.get? ⟨0⟩ = k.spaces.get? ⟨0⟩; rw [spaces])).apply h.1,
      h.2.of_eq (by simp only [KernelData.space?, spaces])⟩
  task {k i t a} h row _ space _ _ :=
    ⟨(Keeps.same (PageStep.setTask _ _ _ row space.symm) rfl).apply h.1, h.2⟩
  stores {k u} h st := ⟨(storeEdits_keeps st).apply h.1, h.2.of_eq (ChildReadsIO.stores_space0 h.2 st)⟩
  queue id info h :=
    ⟨(Keeps.same (PageStep.modifyTask _ id
      (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl)) rfl).apply h.1, h.2⟩
  fatal {k} pid proc status h _ _ _ := by
    have stored := Stored.groupExit k pid proc status (k.threadsInOrder pid)
    have space : (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)).space? ⟨0⟩ =
        k.space? ⟨0⟩ := by
      simp only [KernelData.space?, stored.spaces]
    exact ⟨(groupExit_keeps k pid proc status _).apply h.1, h.2.of_eq space⟩

instance isoPlainEdits : ExactIO.RegularEdits IsoPlain where
  tables {k u} h tasks spaces _ _ store contents :=
    have same : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by simp only [KernelData.space?, spaces]
    ⟨(Keeps.same (contents_step tasks spaces store contents) same).apply h.1, h.2.of_eq same⟩
  sync {k} file h :=
    have same := (ChildReadsIO.sync_reads h.2 file).2
    ⟨(Keeps.same (fun alloc => (ParentFileMemory.sync k alloc file).pages alloc) same).apply h.1,
      h.2.of_eq same⟩
  written {k} file pos bytes h :=
    have same := (ChildReadsIO.writeFile_reads h.2 file pos bytes).2
    ⟨(Keeps.same (fun alloc => (ParentFileMemory.writeFile k alloc file pos bytes).pages alloc)
      same).apply h.1, h.2.of_eq same⟩

/-- **Rows 0, 1, 19, 20.** -/
theorem ioRows : RowIso [0, 1, 19, 20] := by
  intro h s w answers tid r call inv mi pk child pending member ran start
  have begin : IsoPlain s.external := ⟨start, .of_prefix pk⟩
  refine (ExactIO.dispatch_with mi pk begin call child member ?_ ran).1
  intro k id first count stack pre valid boundary h
  exact ⟨(retryGrow_keeps boundary).apply h.1, .of_prefix (prefix_at_growth pre valid boundary)⟩

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
